import Timing

namespace Rule30Submission.TimingCertificate
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.Timing

/-- The leftmost differing cell of a finite comparison travels at full rightward
speed while its common eastern interval shrinks by one at the far end. -/
theorem sweep (x y : Int→Bool) (z e : Int) (lit : x z≠y z)
    (east : ∀j,z<j → j≤e → x j=y j) (t : Nat) (fits : z+2*(t:Int)≤e) :
    evol x t (z+t)≠evol y t (z+t) ∧
    ∀j,z+(t:Int)<j → j≤e-t → evol x t j=evol y t j := by
  induction t with
  | zero => simpa [evol] using And.intro lit east
  | succ t ih =>
    obtain ⟨tip,clear⟩:=ih (by omega)
    constructor
    · rw [evol,evol,show z+((t+1:Nat):Int)-1=z+t by omega,
        clear (z+((t+1:Nat):Int)) (by omega) (by omega),
        clear (z+((t+1:Nat):Int)+1) (by omega) (by omega)]
      exact fun eq=>tip (Bool.xor_left_inj.mp eq)
    · intro j lo hi
      rw [evol,evol,clear (j-1) (by omega) (by omega),clear j (by omega) (by omega),clear (j+1) (by omega) (by omega)]

/-- Purely a test on two launch rows. The first western disagreement at positive
depth L and matching eastern sites 1..L force the first center discrepancy
at time L, with no supplied center trace. -/
theorem arrival (x y : Int→Bool) (p : Int) (L : Nat) (_pos : 0<L)
    (west : westAt x y p 0 L) (east : ∀j : Nat,1≤j → j≤L → x (p+j)=y (p+j)) :
    (∀t<L,evol x t p=evol y t p) ∧ evol x L p≠evol y L p := by
  have band (j : Int) (lo : p-L<j) (hi : j≤p+L) : x j=y j := by
    by_cases left : j≤p
    · have claim:=west.1 (p-j).toNat (by omega)
      simpa only [evol,show p-(((p-j).toNat:Nat):Int)=j by omega] using claim
    · simpa only [show p+(((j-p).toNat:Nat):Int)=j by omega] using east (j-p).toNat (by omega) (by omega)
  have run (t : Nat) (small : t≤L) :=sweep x y (p-L) (p+L) west.2 band t (by omega)
  exact ⟨fun t ht=>(run t (by omega)).2 p (by omega) (by omega),by simpa using (run L le_rfl).1⟩

private theorem restart (a : Nat) : ∀ t p,evol (cell a) t p=cell (a+t) p := by
  intro t
  induction t with
  | zero => simp [evol]
  | succ t ih => intro p;rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

/-- Find an individual lag-P failure between any differing times D steps of size P apart. -/
theorem one_lag (f : Nat→Bool) (s P D : Nat) (apart : f s≠f (s+D*P)) :
    ∃j<D, f (s+j*P+P)≠f (s+j*P) := by
  by_contra! no
  have same (j : Nat) (h : j≤D) : f (s+j*P)=f s := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,no j (by omega),ih (by omega)]
  exact apart (same D le_rfl).symm

/-- A positive-depth finite certificate on the genuine singleton. It furnishes
an individual lag-P witness at t=a+L+jP, strictly before a+L+mP. -/
theorem singleton (a P m L T : Nat) (late : T≤a) (posP : 0<P) (posL : 0<L)
    (west : westAt (cell a) (cell (a+m*P)) 0 0 L)
    (east : ∀j : Nat,1≤j → j≤L → cell a j=cell (a+m*P) j) :
    (∀s<L,cell (a+s) 0=cell (a+m*P+s) 0) ∧
    ∃j<m, let t:=a+L+j*P; T≤t ∧ t<a+L+m*P ∧ cell (t+P) 0≠cell t 0 := by
  obtain ⟨early,fork⟩:=arrival (cell a) (cell (a+m*P)) 0 L posL west (by simpa using east)
  simp only [restart] at early fork
  have aligned : cell (a+L) 0≠cell (a+L+m*P) 0 := by simpa [Nat.add_right_comm] using fork
  obtain ⟨j,hj,bad⟩:=one_lag (fun t=>cell t 0) (a+L) P m aligned
  exact ⟨early,j,hj,by dsimp; exact ⟨by omega,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj posP) _,bad⟩⟩

/-- Under the finite prefix of center agreement, an eastern match of depth d
forces a western match through the same depth. -/
theorem forced_west (x y : Int→Bool) (p : Int) (d : Nat)
    (center : ∀s≤d,evol x s p=evol y s p)
    (east : ∀j : Nat,1≤j → j≤d → x (p+j)=y (p+j)) :
    ∀j : Nat,j≤d → x (p-j)=y (p-j) := by
  classical
  intro j small
  by_contra bad
  have ex : ∃l : Nat, x (p-l)≠y (p-l) := ⟨j,bad⟩
  let l:=Nat.find ex
  have cap : l≤j:=Nat.find_min' ex bad
  have dis : x (p-l)≠y (p-l):=Nat.find_spec ex
  have old : westAt x y p 0 l := ⟨fun s h=>not_not.mp (Nat.find_min ex h),dis⟩
  have pos : 0<l := by
    by_contra! zero
    rw [show l=0 by omega] at dis
    exact dis (by simpa [evol] using center 0 (by omega))
  exact (arrival x y p l pos old (fun k lo hi=>east _ lo (by omega))).2 (center _ (by omega))

/-- The actual pair has a nearest western difference at positive depth at most b.
Agreement of the two center windows only through b suffices to identify exactly
the first mask difference one tick before that depth. -/
theorem pair (a b : Nat) (later : a<b)
    (center : ∀s≤b, cell (a+s) 0=cell (b+s) 0) :
    ∃L : Nat,1≤L ∧ L≤b ∧ westAt (cell a) (cell b) 0 0 L ∧
      (∀s<L-1,(cell (a+s) 0 || cell (a+s) 1)=(cell (b+s) 0 || cell (b+s) 1)) ∧
      (cell (a+(L-1)) 0 || cell (a+(L-1)) 1) ≠ (cell (b+(L-1)) 0 || cell (b+(L-1)) 1) := by
  classical
  have outside : cell a (-(b:Int))≠cell b (-(b:Int)) := by
    rw [cell_eq_false_of_lt _ _ (by omega),cell_left_edge]; decide
  have ex : ∃j : Nat, cell a (-(j:Int))≠cell b (-(j:Int)) := ⟨b,outside⟩
  let L:=Nat.find ex
  have near : L≤b:=Nat.find_min' ex outside
  have diff : cell a (-(L:Int))≠cell b (-(L:Int)):=Nat.find_spec ex
  have pos : 0<L := by
    by_contra! zero
    rw [show L=0 by omega] at diff
    exact diff (by simpa using center 0 (by omega))
  have old : westAt (cell a) (cell b) 0 0 L := by
    refine ⟨fun j lt=>?_,by simpa [evol] using diff⟩
    simpa [evol] using not_not.mp (Nat.find_min ex lt)
  have fork:=(first_iff (cell a) (cell b) 0 (L-1)
    (fun s hs=>by simpa only [restart] using center s (by omega))).mpr (by simpa [show L-1+1=L by omega] using old)
  exact ⟨L,pos,near,old,by simpa only [maskAt,orCol,restart,Int.zero_add] using fork⟩

end Rule30Submission.TimingCertificate
