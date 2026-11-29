import R037

namespace Rule30Submission.RigidRay
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Submission.Collision

/-- Width needed to reconstruct one bit of a word transported left by d sites in h ticks. -/
def width (h d : Nat) := h + max h d

/-- The output at x+h, whose cone starts at x, copies its old eastern site x+h+d. -/
def Copies (v : Row) (h d : Nat) (x : Int) : Prop := evol v h (x+h)=v (x+h+d)

private theorem view (v : Row) (a : Int) (h : Nat) (x : Int) :
    evol (fun z => v (a+z)) h x=evol v h (a+x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih =>
    simp only [evol,ih,show a+(x-1)=a+x-1 by omega,show a+(x+1)=a+x+1 by omega]

/-- An exact transport equation leaves no ambiguity in its western input once
    the next width(h,d) bits have been specified. Both spatial origins are free. -/
theorem previous (u v : Row) (h d : Nat) (pos : 0<h) (x y : Int)
    (hu : Copies u h d x) (hv : Copies v h d y)
    (same : ∀ i : Nat, 0 < i → i ≤ width h d → u (x+i)=v (y+i)) : u x=v y := by
  have l := Nat.le_max_left h d
  have r := Nat.le_max_right h d
  by_contra diff
  have tip := CounterLift.tip_flip (fun z => u (x+z)) (fun z => v (y+z)) h h
    (by
      intro z zl zr
      simpa only [show (z.toNat:Int)=z by omega] using
        same z.toNat (by omega) (by unfold width; omega))
    (by simpa using diff)
  rw [view,view,hu,hv] at tip
  apply tip
  simpa only [Nat.cast_add,Int.add_assoc] using same (h+d) (by omega) (by unfold width; omega)

/-- All n internal bits of a transported segment are fixed by its eastern rim. -/
theorem decode (u v : Row) (h d n : Nat) (pos : 0<h) (a b : Int)
    (hu : ∀ j : Nat,j<n → Copies u h d (a+j))
    (hv : ∀ j : Nat,j<n → Copies v h d (b+j))
    (rim : ∀ j : Nat,n≤j → j<n+width h d → u (a+j)=v (b+j)) :
    ∀ j : Nat,j<n+width h d → u (a+j)=v (b+j) := by
  have cover (m : Nat) (cap : m≤n) : ∀ j : Nat,n≤j+m → j<n+width h d → u (a+j)=v (b+j) := by
    induction m with
    | zero => exact fun j lower upper => rim j (by omega) upper
    | succ m ih =>
      intro j lower upper
      by_cases old : n≤j+m
      · exact ih (by omega) j old upper
      have near : j<n := by omega
      apply previous u v h d pos (a+j) (b+j) (hu j near) (hv j near)
      intro i lo hi
      simpa only [Nat.cast_add,Int.add_assoc] using ih (by omega) (j+i) (by omega) (by omega)
  exact fun j cap => cover n (by omega) j (by omega) cap

/-- Independent information in an arbitrary finite rigid carrier is bounded by
    the size of its eastern rim, uniformly in the length of its interior. -/
theorem word_bound (h d n : Nat) (pos : 0<h) (a : Int) :
    Nat.card {w : Fin (n+width h d)→Bool // ∃ v : Row,
      (∀ j : Nat,j<n → Copies v h d (a+j)) ∧
      (∀ j : Fin (n+width h d), w j=v (a+j.val))} ≤ 2^(width h d) := by
  let R := {w : Fin (n+width h d)→Bool // ∃ v : Row,
    (∀ j : Nat,j<n → Copies v h d (a+j)) ∧ (∀ j : Fin (n+width h d), w j=v (a+j.val))}
  let rim (w : R) (i : Fin (width h d)) := w.val ⟨n+i.val,by omega⟩
  have inj : Function.Injective rim := by
    intro l r eq
    obtain ⟨u,hu,lu⟩ := l.property
    obtain ⟨v,hv,rv⟩ := r.property
    have shared (j : Nat) (lo : n≤j) (hi : j<n+width h d) : u (a+j)=v (a+j) := by
      let k : Fin (width h d) := ⟨j-n,by omega⟩
      have eq' := congrFun eq k
      simp only [rim,lu,rv] at eq'
      simpa only [k,show n+(j-n)=j by omega] using eq'
    apply Subtype.ext
    funext j
    rw [lu,rv]
    exact decode u v h d n pos a a hu hv shared j.val j.isLt
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Nat.card_le_card_of_injective rim inj

/-- Under one tick of exact unit left transport, the nonlinear Rule 30 gate
    forbids any black bit with two transport equations immediately to its east. -/
theorem unit_white (v : Row) (x : Int) (a : Copies v 1 1 x) (b : Copies v 1 1 (x+1)) :
    v x=false := by
  change rule (v (x+1-1)) (v (x+1)) (v (x+1+1))=v (x+1+1) at a
  change rule (v (x+1+1-1)) (v (x+1+1)) (v (x+1+1+1))=v (x+1+1+1) at b
  simp only [Int.add_sub_cancel] at a b
  exact (by decide : ∀ a b c d : Bool, rule a b c=c → rule b c d=d → a=false) _ _ _ _ a b

/-- A single exact left transport of an entire eastern tail forces that input
    tail to be spatially periodic from its first site. No prior time rigidity
    or periodicity assumption on the row is required. -/
theorem spatial_period (v : Row) (h d : Nat) (pos : 0<h) (a : Int)
    (transport : ∀ j : Nat, Copies v h d (a+j)) :
    ∃ S : Nat, 0<S ∧ S≤2^(width h d) ∧ ∀ j : Nat,v (a+j+S)=v (a+j) := by
  classical
  let W := width h d
  let C := 2^W
  have wp : 0<W := by dsimp [W,width]; omega
  let word (x : Nat) (i : Fin W) := v (a+x+i.val)
  let survives (s : Fin (C+1)) (H : Nat) :=
    0<s.val ∧ ∀ j≤H,v (a+j+s.val)=v (a+j)
  have window (H : Nat) : ∃ s : Fin (C+1), survives s H := by
    have make (b c : Nat) (lt : b<c) (cap : c≤C) (eq : word (H+b)=word (H+c)) :
        ∃ s : Fin (C+1), survives s H := by
      let s := c-b
      have sl : 0<s := by dsimp [s]; omega
      refine ⟨⟨s,by dsimp [s]; omega⟩,sl,?_⟩
      intro j small
      have shared (k : Nat) (lower : H+b≤k) (upper : k<H+b+W) :
          v (a+k)=v (a+s+k) := by
        have eq' := congrFun eq ⟨k-(H+b),by omega⟩
        change v (a+(H+b:Nat)+(k-(H+b):Nat))=v (a+(H+c:Nat)+(k-(H+b):Nat)) at eq'
        convert eq' using 2 <;> dsimp [s] <;> omega
      have kl (k : Nat) (_ : k<H+b) : Copies v h d (a+s+k) := by
        simpa only [Nat.cast_add,Int.add_assoc] using transport (s+k)
      have ok := decode v v h d (H+b) pos a (a+s) (fun k _ => transport k) kl shared j (by
        change j<H+b+W; omega)
      change v (a+j+s)=v (a+j)
      simpa only [show a+j+(s:Int)=a+s+j by omega] using ok.symm
    obtain ⟨b,c,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (C+1) => word (H+i.val)) (by simp [C])
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact make b.val c.val lt (by omega) eq
    · exact make c.val b.val gt (by omega) eq.symm
  have all : ∃ s : Fin (C+1), ∀ H, survives s H := by
    by_contra! fail
    obtain ⟨H,no⟩ := (PairTree.common_cutoff Finset.univ survives
      (fun s _ _ le ok => ⟨ok.1,fun j jl => ok.2 j (by omega)⟩)).mp (fun s _ => fail s)
    obtain ⟨s,ok⟩ := window H
    exact no s (Finset.mem_univ s) ok
  obtain ⟨s,good⟩ := all
  exact ⟨s.val,(good 0).1,by have bound := s.isLt; change s.val≤C; omega,
    fun j => (good j).2 j (by omega)⟩

/-- If a genuine repeated carrier copies the entire eastern suffix d places
    left each h ticks, the sampled complete eastern row locks to a common
    temporal period. This includes every fixed clipped-distance readout. -/
theorem sampled_lock (v : Row) (T h d : Nat) (pos : 0<h) (a : Int)
    (transport : ∀ m j : Nat,
      evol v (T+(m+1)*h) (a+j)=evol v (T+m*h) (a+j+d)) :
    ∃ S : Nat, 0<S ∧ S≤2^(width h d) ∧ ∀ m j : Nat,
      evol v (T+(m+S)*h) (a+j)=evol v (T+m*h) (a+j) := by
  have first (j : Nat) : Copies (evol v T) h d (a+j) := by
    unfold Copies
    rw [← CounterLift.shift]
    simpa only [Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.cast_add,Int.add_assoc]
      using transport 0 (j+h)
  obtain ⟨S,sp,sc,period⟩ := spatial_period (evol v T) h d pos a first
  have many (k j : Nat) : evol v T (a+j+(k*S:Nat))=evol v T (a+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.cast_add,← Int.add_assoc]
      calc
        _ = evol v T (a+j+(k*S:Nat)) := by
          simpa only [Nat.cast_add,Int.add_assoc] using period (j+k*S)
        _ = _ := ih
  have sample (m j : Nat) : evol v (T+m*h) (a+j)=evol v T (a+(j+m*d:Nat)) := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [transport m j,show a+j+d=a+(j+d:Nat) by omega,ih,Nat.succ_mul]
      congr 2
      omega
  refine ⟨S,sp,sc,?_⟩
  intro m j
  rw [sample,sample,Nat.add_mul,Nat.mul_comm S d]
  simpa only [Nat.cast_add,Int.add_assoc] using many d (j+m*d)

/-- The occupied right edge of a finite seed directly breaks any nontrivial
    exact left transport at the cone starting on that edge. -/
theorem finite_edge (v : Row) (l r : Int) (h d : Nat) (pos : 0<h)
    (hull : SeedInvariant.Hull v l r) : ¬Copies v h d r := by
  intro copy
  have black := (SeedInvariant.edges v l r hull h).2.1
  have white := hull.2.2 (r+h+d) (Or.inr (by omega))
  unfold Copies at copy
  rw [black,white] at copy
  contradiction

/-- The all-black Rule 150 row is preserved and therefore admits exact left
    transport at unit speed. It refutes the nonlinear all-white conclusion
    with the linear local rule substituted. -/
theorem rule150_control : ∃ v : Row, (∀ x, v x=true) ∧
    ∀ x : Int, xor (v (x-1)) (g150 (v x) (v (x+1)))=v (x+1) :=
  ⟨fun _ => true,fun _ => rfl,fun _ => rfl⟩

end Rule30Submission.RigidRay
