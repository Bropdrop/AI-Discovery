import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30RightPeriods

namespace Rule30Submission.SourceMemory
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods

abbrev Field := Int → Bool
def add (x y : Field) : Field := fun p => xor (x p) (y p)
def three (l c r : Bool) := xor l (xor c r)
def L (x : Field) : Field := fun p => three (x (p-1)) (x p) (x (p+1))
def run (z : Field) : Nat → Field
  | 0 => z
  | t+1 => L (run z t)
def Q (t : Nat) : Field := fun p => cell t p && cell t (p+1)

private theorem add_L (x y : Field) : L (add x y)=add (L x) (L y) := by
  funext p
  simp [L,three,add,Bool.xor_left_comm,Bool.xor_comm]

private theorem add_run (x y : Field) (t : Nat) :
    run (add x y) t=add (run x t) (run y t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,add_L]; rfl

private theorem actual (t : Nat) : cell (t+1)=add (L (cell t)) (Q t) := by
  funext p
  exact (by decide : ∀ l c r : Bool, rule l c r=xor (three l c r) (c && r)) _ _ _

-- A period at the additive center lifts to every reflected pair at the same onset.
def shell (z : Field) (k : Nat) := xor (z (-(k:Int))) (z k)

private theorem shell_one (z : Field) : shell z 1=xor (L z 0) (z 0) := by
  simp [shell,L,three,Bool.xor_comm]

private theorem shell_step (z : Field) (k : Nat) :
    shell z (k+2)=three (shell (L z) (k+1)) (shell z (k+1)) (shell z k) := by
  simp only [shell,L,three]
  rw [show -((k+1:Nat):Int)-1= -((k+2:Nat):Int) by omega,
    show -((k+1:Nat):Int)+1= -(k:Int) by omega,
    show ((k+1:Nat):Int)-1=(k:Int) by omega,
    show ((k+1:Nat):Int)+1=((k+2:Nat):Int) by omega]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem lift_center_period (z : Field) (T P : Nat)
    (h : ∀ t≥T, run z (t+P) 0=run z t 0) (k : Nat) :
    ∀ t≥T, shell (run z (t+P)) k=shell (run z t) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht
    cases k with
    | zero => simp [shell]
    | succ k =>
      cases k with
      | zero =>
        rw [shell_one,shell_one]
        change xor (run z (t+P+1) 0) _=xor (run z (t+1) 0) _
        rw [show t+P+1=t+1+P by omega,h (t+1) (by omega),h t ht]
      | succ k =>
        rw [shell_step,shell_step]
        change three (shell (run z (t+P+1)) (k+1)) _ _ = three (shell (run z (t+1)) (k+1)) _ _
        rw [show t+P+1=t+1+P by omega,ih (k+1) (by omega) (t+1) (by omega),
          ih (k+1) (by omega) t ht,ih k (by omega) t ht]

-- The outermost asymmetric shell propagates outward without changing its bit.
def Outer (z : Field) (k : Nat) := shell z k=true ∧ ∀ j>k, shell z j=false

private theorem next_outer (z : Field) (k : Nat) (h : Outer z k) : Outer (L z) (k+1) := by
  have eqn (j : Nat) : shell (L z) (j+1)=three (shell z (j+2)) (shell z (j+1)) (shell z j) := by
    have e := shell_step z j
    rw [e]; simp [three,Bool.xor_left_comm,Bool.xor_comm]
  constructor
  · rw [eqn,h.2 _ (by omega),h.2 _ (by omega),h.1]; rfl
  · intro j hj
    obtain ⟨m,rfl⟩ : ∃ m,j=m+1 := ⟨j-1,by omega⟩
    rw [eqn,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]; rfl

theorem asymmetric_trace (z : Field) (k : Nat) (h : Outer z k) :
    ¬ EventuallyPeriodic (fun t => run z t 0) := by
  have moving (t : Nat) : Outer (run z t) (k+t) := by
    induction t with
    | zero => exact h
    | succ t ih => exact next_outer _ _ ih
  rintro ⟨T,P,hP,per⟩
  have e := lift_center_period z T P per (k+(T+P)) T (by omega)
  rw [(moving _).1,(moving T).2 _ (by omega)] at e
  contradiction

structure Boundary (z : Field) (k : Nat) (v : Bool) : Prop where
  west : z (-(k:Int))=v
  east : z k=false
  outside : ∀ x, x < -(k:Int) ∨ (k:Int)<x → z x=false

private theorem spread (z : Field) (k : Nat) (v : Bool) (h : Boundary z k v) :
    Boundary (L z) (k+1) v := by
  constructor
  · simp only [L,three,h.outside _ (Or.inl (by omega : -((k+1:Nat):Int)-1 < -(k:Int))),
      h.outside _ (Or.inl (by omega : -((k+1:Nat):Int) < -(k:Int))),
      show -((k+1:Nat):Int)+1= -(k:Int) by omega,h.west,Bool.false_xor]
  · rw [L,show ((k+1:Nat):Int)-1=(k:Int) by omega,h.east,h.outside _ (Or.inr (by omega)),
     h.outside _ (Or.inr (by omega))]; rfl
  · intro x hx
    have quiet (y : Int) (e : x-1≤y ∧ y≤x+1) := h.outside y (by rcases hx with h|h <;> omega)
    rw [L,quiet _ (by omega),quiet _ (by omega),quiet _ (by omega)]; rfl

private theorem source_boundary (a : Nat) : Boundary (Q (a+1)) (a+1) true := by
  constructor
  · unfold Q
    rw [cell_left_edge]
    have e := D_one a
    simpa [D,show (1:Int)-((a+1:Nat):Int)= -((a+1:Nat):Int)+1 by omega] using e
  · rw [Q,cell_eq_false_of_gt (a+1) (((a+1:Nat):Int)+1) (by omega),Bool.and_false]
  · intro x hx
    rcases hx with h|h
    · simp [Q,cell_eq_false_of_lt _ _ h]
    · simp [Q,cell_eq_false_of_gt _ _ h]

-- Select actual emissions at ages a+1 through a+n and align at age a+n+1.
def block (a : Nat) (useRow : Nat → Bool) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (block a useRow n)) (fun x => useRow n && Q (a+n+1) x)

def parity (useRow : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => xor (parity useRow n) (useRow n)

theorem block_boundary (a : Nat) (useRow : Nat → Bool) (n : Nat) :
    Boundary (block a useRow n) (a+n) (parity useRow n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have l := spread _ _ _ ih
    have q := source_boundary (a+n)
    rw [show a+(n+1)=a+n+1 by omega]
    constructor
    · simp only [block,add,l.west,q.west,Bool.and_true,parity]
    · simp only [block,add,l.east,q.east,Bool.and_false,Bool.xor_self]
    · intro x hx
      simp only [block,add,l.outside x hx,q.outside x hx,Bool.and_false,Bool.xor_self]

theorem odd_sources (a n : Nat) (useRow : Nat → Bool) (h : parity useRow n=true) :
    ¬ EventuallyPeriodic (fun t => run (block a useRow n) t 0) := by
  have b := block_boundary a useRow n
  apply asymmetric_trace _ (a+n)
  constructor
  · rw [shell,b.west,b.east,h]; rfl
  · intro j hj
    rw [shell,b.outside _ (Or.inl (by omega)),b.outside _ (Or.inr (by omega))]; rfl

def net (A : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (net A n)) (Q (A+n))

theorem duhamel (A t : Nat) : cell (A+t)=add (run (cell A) t) (net A t) := by
  induction t with
  | zero => funext x; simp [run,net,add]
  | succ t ih =>
    rw [show A+(t+1)=A+t+1 by omega,actual,ih,add_L]
    funext x; simp [net,run,add]

theorem aligned_split (A n t : Nat) :
    net A (n+t)=add (run (net A n) t) (net (A+n) t) := by
  induction t with
  | zero => funext x; simp [net,run,add]
  | succ t ih =>
    rw [show n+(t+1)=n+t+1 by omega,net,ih,add_L]
    funext x; simp [net,run,add,Nat.add_assoc]

theorem all_rows (a n : Nat) : block a (fun _ => true) n=net (a+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [block,net,ih,show a+1+n=a+n+1 by omega]

private theorem parity_two (n : Nat) : parity (fun _ => true) (2*n+1)=true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1)+1=(2*n+1)+1+1 by omega,parity,parity,ih]; rfl

-- Cancellation of every common future emission leaves an aperiodic center stream.
theorem odd_restart_difference (a m : Nat) :
    ¬ EventuallyPeriodic (fun t =>
      xor (net (a+1) (2*m+1+t) 0) (net ((a+1)+(2*m+1)) t 0)) := by
  have e := odd_sources a (2*m+1) (fun _ => true) (parity_two m)
  rw [all_rows] at e
  simpa only [aligned_split (a+1) (2*m+1),add,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using e

theorem bounded_asymmetry (z : Field) (B k : Nat) (different : shell z k=true)
    (bounded : ∀ j>B, shell z j=false) : ¬ EventuallyPeriodic (fun t => run z t 0) := by
  intro per
  have descend (m : Nat) : ∀ j, B<j+m → shell z j=false := by
    induction m with
    | zero => exact bounded
    | succ m ih =>
      intro j hj
      cases e : shell z j with
      | false => rfl
      | true => exact False.elim (asymmetric_trace z j ⟨e,fun l hl => ih l (by omega)⟩ per)
  have h := descend (B+1) k (by omega)
  rw [different] at h
  contradiction

private theorem outside_shell (A k : Nat) (h : A<k) : cell A (-(k:Int))=false ∧ cell A k=false :=
  ⟨cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_gt _ _ (by omega)⟩

-- Both dyadic ages are odd; only the older age parity is needed.
theorem pair_linear_aperiodic (A B : Nat) (odd : B%2=1) (gap : A+2<B) :
    ¬ EventuallyPeriodic (fun t => run (add (cell A) (cell B)) t 0) := by
  have w := D_step 0 (B-1)
  rw [D_zero,show D 1 (B-1)=true from (show B-1=B-2+1 by omega) ▸ D_one (B-2)] at w
  have west : cell B (-((B-2:Nat):Int))=false := by
    rw [show B-1+1=B by omega] at w
    change cell B ((2:Nat)- (B:Int))=false at w
    convert w using 2; omega
  have e := R_two_eq_one B
  rw [R_one_eq,odd] at e
  have east : cell B ((B-2:Nat):Int)=true := by
    change cell B ((B:Int)-2)=true at e
    convert e using 2; omega
  apply bounded_asymmetry _ B (B-2)
  · obtain ⟨l,r⟩ := outside_shell A (B-2) (by omega)
    simp only [shell,add,l,r,west,east]; rfl
  · intro j hj
    obtain ⟨l,r⟩ := outside_shell A j (by omega)
    obtain ⟨u,v⟩ := outside_shell B j hj
    simp only [shell,add,l,r,u,v]; rfl

theorem pair_source_obligation (A B S : Nat) (odd : B%2=1) (gap : A+2<B)
    (silent : ∀ t≥S, cell (A+t) 0=cell (B+t) 0) :
    ¬ EventuallyPeriodic (fun t => xor (net A t 0) (net B t 0)) := by
  have agrees (t : Nat) (ht : S≤t) :
      run (add (cell A) (cell B)) t 0=xor (net A t 0) (net B t 0) := by
    have e := silent t ht
    rw [duhamel A t,duhamel B t] at e
    rw [add_run]
    change xor _ _ = xor _ _
    change xor _ _ = xor _ _ at e
    revert e
    exact (by decide : ∀ a b c d : Bool, xor a c=xor b d → xor a b=xor c d) _ _ _ _
  rintro ⟨T,P,hP,per⟩
  apply pair_linear_aperiodic A B odd gap
  exact ⟨max T S,P,hP,fun t ht => by
    dsimp only at per ⊢
    rw [agrees (t+P) (by omega),agrees t (by omega),per t (by omega)]⟩

-- An artificial paired schedule resets the field and keeps its center silent.
def point (k : Nat) : Field := fun x => decide (x= -(k:Int))

theorem artificial_pair (a : Nat) :
    Boundary (point (a+1)) (a+1) true ∧
    Boundary (L (point (a+1))) (a+2) true ∧ point (a+1) 0=false ∧
    add (L (point (a+1))) (L (point (a+1)))=(fun _ => false) := by
  have h : Boundary (point (a+1)) (a+1) true := by
    constructor
    · simp [point]
    · simp only [point,decide_eq_false_iff_not]; omega
    · intro x hx; simp only [point,decide_eq_false_iff_not]; omega
  refine ⟨h,spread _ _ _ h,?_,?_⟩
  · simp only [point,decide_eq_false_iff_not]; omega
  · funext x; simp [add]

private theorem inner_source_zero (t : Nat) : Q (t+2) (-((t+2:Nat):Int)+1)=false := by
  have w := D_step 0 (t+1)
  rw [D_zero,D_one] at w
  have h : cell (t+2) (-((t+2:Nat):Int)+1+1)=false := by
    change cell (t+2) (2-((t+2:Nat):Int))=false at w
    convert w using 2; omega
  simp only [Q,h,Bool.and_false]

-- Genuine successive emissions cannot perform that exact two-tick reset.
theorem actual_pair_survives (a : Nat) :
    add (L (Q (a+2))) (Q (a+3)) (-((a+2:Nat):Int))=true := by
  have b := source_boundary (a+1)
  have e := inner_source_zero (a+1)
  rw [show -(((a+1)+2:Nat):Int)+1= -((a+2:Nat):Int) by omega] at e
  change Q (a+3) (-((a+2:Nat):Int))=false at e
  simp only [add,L,three,b.outside _ (Or.inl (by omega : -((a+2:Nat):Int)-1 < -((a+2:Nat):Int))),
    b.west,inner_source_zero a,e]
  rfl

end Rule30Submission.SourceMemory
