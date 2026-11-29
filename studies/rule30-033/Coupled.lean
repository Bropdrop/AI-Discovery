import R032

namespace Rule30Submission.Coupled
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.ReservoirCount

/-- One starting cone comprises coordinates -H through K+H inclusive. -/
private def pad (H K : Nat) (v : Word (2*H+K+1)) (z : Int) : Bool :=
  if q : 0≤z+H ∧ (z+H).toNat<2*H+K+1 then v ⟨(z+H).toNat,q.2⟩ else false

def Reads {K : Nat} (x : Int→Bool) (H : Nat) (w : Word K) : Prop :=
  ∀ j : Fin K, evol x H ((j.val+1:Nat):Int)=w j

/-- The intermediate rows and center bits all come from the same finite
starting cone. A common clock is required across the two cones in Joint. -/
def Accepts {P K : Nat} (pos : 0<P) (H : Nat) (c : Word P) (w : Word K) : Prop :=
  ∃ v : Word (2*H+K+1), (∀ t : Fin (H+1), evol (pad H K v) t.val 0 =
    c ⟨t.val%P,Nat.mod_lt _ pos⟩) ∧ Reads (pad H K v) H w

def Joint {K : Nat} (P H : Nat) (pos : 0<P) (u v : Word K) : Prop :=
  ∃ c : Word P, Accepts pos H c u ∧ Accepts pos H c v

/-- Clipping the starting row to the finite cone loses no constraints on
any of the observed center times or on the entire final eastern word. -/
theorem accepts_iff {P K : Nat} (pos : 0<P) (H : Nat) (c : Word P) (w : Word K) :
    Accepts pos H c w ↔ ∃ x : Int→Bool, (∀ t : Fin (H+1), evol x t.val 0 =
      c ⟨t.val%P,Nat.mod_lt _ pos⟩) ∧ Reads x H w := by
  constructor
  · rintro ⟨v,cl,reading⟩; exact ⟨pad H K v,cl,reading⟩
  · rintro ⟨x,cl,reading⟩
    let v : Word (2*H+K+1) := fun j=>x ((j.val:Int)-H)
    have same (z : Int) (lo : -(H:Int)≤z) (hi : z≤(K:Int)+H) : pad H K v z=x z := by
      simp only [pad,dite_eq_left (by omega : 0≤z+H ∧ (z+H).toNat<2*H+K+1),v,
        show ((z+H).toNat:Int)-H=z by omega]
    refine ⟨v,fun t=>?_,fun j=>?_⟩
    · exact (CounterLift.light _ _ t.val 0 (fun z l r=>same z (by omega) (by omega))).trans (cl t)
    · exact (CounterLift.light _ _ H ((j.val+1:Nat):Int) (fun z l r=>same z (by omega) (by omega))).trans (reading j)

/-- A cofinally occurring pair of singleton words on one periodic-center
phase passes the same finite coupled test at every history depth. -/
theorem necessary {N P K : Nat} (pos : 0<P) (period : ∀ t≥N,cell (t+P) 0=cell t 0)
    (u v : Word K) (hu : RecurrentComponent.Cofinal (RichReturn.word N P K) u)
    (hv : RecurrentComponent.Cofinal (RichReturn.word N P K) v) (H : Nat) : Joint P H pos u v := by
  let base := N+H*P-H
  have size := Nat.le_mul_of_pos_right H pos
  have above : N≤base := by dsimp [base]; omega
  have end_ : base+H=N+H*P := by dsimp [base]; omega
  let c : Word P := fun s=>cell (base+s.val) 0
  have phase (t : Nat) : cell (base+t) 0=cell (base+t%P) 0 := by
    have e:=periodic_mul (f:=fun n=>cell n 0) period (t/P) (base+t%P) (by omega)
    have split := Nat.mod_add_div t P
    rw [Nat.mul_comm P] at split
    rwa [show base+t%P+t/P*P=base+t by omega] at e
  have one (w : Word K) (often : RecurrentComponent.Cofinal (RichReturn.word N P K) w) :
      Accepts pos H c w := by
    obtain ⟨m,late,eq⟩:=often H
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le late
    let t:=base+j*P
    have actual (s : Nat) (i : Int) : evol (evol seed t) s i=cell (t+s) i :=
      (CounterLift.shift seed t s i).symm.trans (evol_seed _ _)
    refine (accepts_iff pos H c w).mpr ⟨evol seed t,?_,?_⟩
    · intro s
      rw [actual,show t+s.val=base+s.val+j*P by dsimp [t]; omega,
        periodic_mul (f:=fun n=>cell n 0) period j (base+s.val) (by omega),phase]
    · intro z
      rw [actual,show t+H=N+(H+j)*P by dsimp [t]; rw [Nat.add_mul]; omega]
      exact congrFun eq z
  exact ⟨c,one u hu,one v hv⟩

/-- Four eastern bits of the two-tick predecessor. -/
private structure Four where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

private def quad (x : Int→Bool) (i : Int) : Four := ⟨x (i-1),x i,x (i+1),x (i+2)⟩

private def back (y : Bool) (q : Four) : Four :=
  ⟨xor (xor y (q.a || q.b)) (rule q.a q.b q.c || rule q.b q.c q.d),q.a,q.b,q.c⟩

private theorem one_back (x : Int→Bool) (i : Int) :
    back (evol x 2 (i+1)) (quad x (i+1)) = quad x i := by
  simp only [quad,back,evol,add_sub_cancel_right,show i+1+1=i+2 by omega,
    show i+2-1=i+1 by omega,show i+1+2=i+2+1 by omega]
  generalize x (i-1)=a
  generalize x i=b
  generalize x (i+1)=c
  generalize x (i+2)=d
  generalize x (i+2+1)=e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private def decode (w : Nat→Bool) : Nat→Four→Four
  | 0,q=>q
  | k+1,q=>decode w k (back (w k) q)

private theorem reconstruct (x : Int→Bool) (w : Nat→Bool) (k : Nat)
    (h : ∀ j<k,evol x 2 ((j+1:Nat):Int)=w j) :
    decode w k (quad x (k:Int))=quad x 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [decode,←h k (by omega),Nat.cast_succ,one_back]
    exact ih (fun j hj=>h j (by omega))

private def colors (q : Four) := (q.b,rule q.a q.b q.c)

def packed (k n : Nat) : Word k := fun j=>n.testBit j.val

/-- The only case splits in this elimination are the sixteen choices of a
four-bit eastern suffix; every earlier site is determined by left inversion. -/
private theorem table (q : Four) :
    colors (decode (321:Nat).testBit 12 q)=(false,false) ∧
    colors (decode (385:Nat).testBit 12 q)≠(false,false) := by
  rcases q with ⟨a,b,c,d⟩
  decide +revert

theorem two_histories (x : Int→Bool) :
    (Reads x 2 (packed 12 321) → (evol x 0 0,evol x 1 0)=(false,false)) ∧
    (Reads x 2 (packed 12 385) → (evol x 0 0,evol x 1 0)≠(false,false)) := by
  constructor
  · intro h
    have q:=reconstruct x (321:Nat).testBit 12 (fun j hj=>h ⟨j,hj⟩)
    have e:=(table (quad x ((12:Nat):Int))).1
    rw [q] at e; exact e
  · intro h
    have q:=reconstruct x (385:Nat).testBit 12 (fun j hj=>h ⟨j,hj⟩)
    have e:=(table (quad x ((12:Nat):Int))).2
    rw [q] at e; exact e

/-- A genuine candidate at period three fails the simultaneous two-tick
test, although its single-coordinate predecessor tests can both accept white. -/
theorem excluded : ¬Joint 3 2 (by decide) (packed 12 321) (packed 12 385) := by
  rintro ⟨c,⟨a,ca,wa⟩,b,cb,wb⟩
  have same (t : Fin 3) : evol (pad 2 12 a) t.val 0=evol (pad 2 12 b) t.val 0 :=
    (ca t).trans (cb t).symm
  have first_ := (two_histories _).1 wa
  apply (two_histories _).2 wb
  exact (congrArg₂ Prod.mk (same (0 : Fin 3)) (same (1 : Fin 3))).symm.trans first_

/-- Realize the specified two predecessor colors and a white present
center using a genuinely finite Rule 30 seed in the required cone. -/
def RealPair (n : Nat) (p : Bool × Bool) : Prop := ∃ seedBits : Word 17,
  let x := pad 2 12 seedBits
  Reads x 2 (packed 12 n) ∧ (evol x 0 0,evol x 1 0)=p ∧ evol x 2 0=false

private def trial (a n : Nat) (p : Bool×Bool) : Prop :=
  let x := pad 2 12 (packed 17 a)
  Reads x 2 (packed 12 n) ∧ (evol x 0 0,evol x 1 0)=p ∧ evol x 2 0=false

private theorem samples : trial 657 321 (false,false) ∧ trial 806 385 (true,false) ∧
    trial 10236 385 (true,true) ∧ trial 36866 385 (false,true) := by
  unfold trial Reads
  decide +kernel

/-- Exact predecessor-color sets, already realized by finite seeds and with
the current center held white. In particular each coordinate separately
admits white for both words, but the full pairs have disjoint histories. -/
theorem marginals (p : Bool×Bool) : (RealPair 321 p ↔ p=(false,false)) ∧
    (RealPair 385 p ↔ p≠(false,false)) := by
  constructor
  · constructor
    · rintro ⟨v,read_,eq,_⟩
      exact eq.symm.trans ((two_histories _).1 read_)
    · rintro rfl
      exact ⟨packed 17 657,samples.1⟩
  · constructor
    · rintro ⟨v,read_,eq,_⟩ h
      exact (two_histories _).2 read_ (eq.trans h)
    · rcases p with ⟨l,r⟩
      cases l <;> cases r
      · exact fun h=>False.elim (h rfl)
      · exact fun _=>⟨packed 17 36866,samples.2.2.2⟩
      · exact fun _=>⟨packed 17 806,samples.2.1⟩
      · exact fun _=>⟨packed 17 10236,samples.2.2.1⟩

attribute [local irreducible] PairTree.candidates
/-- The separated words are members of the original nonwhite-prefix pair
family. Only simultaneous actual occurrence is excluded. -/
theorem candidate : (packed 12 321,packed 12 385) ∈ PairTree.candidates 3 := by
  refine (PairTree.mem_candidates 3 (packed (4*3) 321) (packed (4*3) 385)).2 ⟨?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  refine ⟨{1},by simp,?_⟩
  intro j mem
  obtain rfl := Finset.mem_singleton.mp mem
  exact ⟨by decide,by decide,by decide +kernel⟩

theorem singleton_exclusion (N : Nat) (period : ∀ t≥N,cell (t+3) 0=cell t 0) :
    ¬(RecurrentComponent.Cofinal (RichReturn.word N 3 12) (packed 12 321) ∧
      RecurrentComponent.Cofinal (RichReturn.word N 3 12) (packed 12 385)) :=
  fun h => excluded (necessary (by decide) period _ _ h.1 h.2 2)

end Rule30Submission.Coupled
