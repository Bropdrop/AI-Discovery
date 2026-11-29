import AncestralRays

namespace Rule30Submission.AncestralTest
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.LineageHull Rule30Submission.Collision

private theorem single_edges : Leftmost Rule30Realization.seed 0 ∧ Rightmost Rule30Realization.seed 0 := by
  constructor <;> constructor <;> simp [Rule30Realization.seed] <;> omega

/-- Both snapshots enter the exact R029 ancestry test. The stripe passes
    the western half at every age; its eastern mark recovers m, not zero. -/
theorem ancestry (m t : Nat) (hm : 0<m) :
    (Leftmost (bond Rule30Realization.seed (t+1)) (-(t:Int)-1) ∧
     Rightmost (mark Rule30Realization.seed t) (t:Int)) ∧
    (Leftmost (bond (AncestralComb.seed m) (t+1)) (-(t:Int)-1) ∧
     Rightmost (mark (AncestralComb.seed m) t) ((m:Int)+t)) ∧
    ¬(Leftmost (bond (AncestralComb.seed m) (t+1)) (-(t:Int)-1) ∧
      Rightmost (mark (AncestralComb.seed m) t) (t:Int)) := by
  obtain ⟨l,r⟩:=single_edges
  obtain ⟨b,w,e,v⟩:=AncestralComb.leftmost m hm
  have l' : Leftmost (AncestralComb.seed m) 0:=⟨b,w⟩
  have r' : Rightmost (AncestralComb.seed m) m:=⟨e,v⟩
  have left_ := observe _ _ _ t l r
  have right_ := observe _ _ _ t l' r'
  simp only [zero_add,zero_sub] at left_ right_
  refine ⟨left_,right_,?_⟩
  intro h
  have a := (singleton_iff (AncestralComb.seed m) t 0 ⟨0,m,l',r'⟩).mp (by simpa using h)
  rw [a] at e
  simp [one] at e; omega

/-- The spatial shift compensates one tick of rightward transport. -/
def defect (f : Nat→Field) (t : Nat) (x : Int) := xor (f (t+1) x) (f t (x-1))

def iterate (f : Nat→Field) : Nat→Nat→Field
  | 0 => f
  | k+1 => defect (iterate f k)

/-- In the stripe controls, the complementary phases expose two unit bits
    that travel together, irrespective of the cap distance. -/
theorem stripe_first (m t : Nat) (x : Int) :
    defect (AncestralRays.rays m) t x=xor (decide (x=(t:Int))) (decide (x=(t:Int)+m)) := by
  have s : (x-1=(t:Int)-1) ↔ x=t := by omega
  have u : (x-1=(t:Int)+m-1) ↔ x=(t:Int)+m := by omega
  have flip : AncestralComb.evenSite (x-1)=! AncestralComb.evenSite x := by
    unfold AncestralComb.evenSite
    by_cases h : x%2=0 <;> simp [h,show (x-1)%2=0 ↔ ¬x%2=0 by omega]
  have clock : ((t+1)%2==1)=!(t%2==1) := by
    by_cases e : t%2=1
    · rw [e,show (t+1)%2=0 by omega]; rfl
    · rw [show t%2=0 by omega,show (t+1)%2=1 by omega]; rfl
  simp only [defect,AncestralRays.rays,show ((t+1:Nat):Int)-1=t by omega,
    show ((t+1:Nat):Int)+m-1=(t:Int)+m by omega,s,u,clock,flip]
  exact (by decide : ∀ a b c d : Bool,
    xor (xor (a && !b) (c && d)) (xor (a && b) (c && !d))=xor a c) _ _ _ _

theorem stripe_second (m t : Nat) (x : Int) :
    defect (defect (AncestralRays.rays m)) t x=false := by
  rw [defect,stripe_first,stripe_first]
  simp only [show (x=(t+1:Nat)) ↔ x-1=(t:Int) by omega,
    show (x=(t+1:Nat)+m) ↔ x-1=(t:Int)+m by omega,Bool.xor_self]

def lagged (P t : Nat) (x : Int) := xor (Q (t+P) x) (Q t x)

private theorem single_west (t : Nat) (pos : 0<t) : Leftmost (Q t) (-(t:Int)) := by
  have w := (observe _ 0 0 (t-1) single_edges.1 single_edges.2).1
  rw [show t-1+1=t by omega,show (0:Int)-(t-1:Nat)-1= -(t:Int) by omega] at w
  have eqn : bond Rule30Realization.seed t=Q t := by funext z; simp [bond,Q,evol_seed]
  rwa [eqn] at w

private theorem west_of (t : Nat) (x : Int) (outside : x< -(t:Int)) : Q t x=false := by
  cases t with
  | zero => simp [Q,cell,show x≠0 by omega]
  | succ t => exact (single_west _ (by omega)).2 _ outside

private theorem east_of (t : Nat) (x : Int) (outside : (t:Int)≤x) : Q t x=false := by
  simp [Q,cell_eq_false_of_gt t (x+1) (by omega)]

/-- An arbitrary number of transport differences cannot erase the western
    source of any actual time shift. The reflected point stays white. -/
theorem actual_hull (P : Nat) (pos : 0<P) (k t : Nat) :
    Leftmost (iterate (lagged P) k t) (-((t+P+k:Nat):Int)) ∧
    ∀ x : Int, (t+P+k:Nat)≤x → iterate (lagged P) k t x=false := by
  induction k generalizing t with
  | zero =>
    simp only [Nat.add_zero,iterate]
    have w:=single_west (t+P) (by omega)
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [lagged,w.1,west_of t (-((t+P:Nat):Int)) (by omega),Bool.xor_false]
    · intro x hx
      simp only [lagged,w.2 x hx,west_of t x (by omega),Bool.false_xor]
    · intro x hx
      simp only [lagged,east_of (t+P) x hx,east_of t x (by omega),Bool.false_xor]
  | succ k ih =>
    obtain ⟨l₁,r₁⟩:=ih (t+1)
    obtain ⟨l₀,r₀⟩:=ih t
    have clock : t+1+P+k=t+P+(k+1) := by omega
    rw [clock] at l₁ r₁
    refine ⟨⟨?_,?_⟩,?_⟩
    · change xor _ _=true
      rw [l₁.1,l₀.2 _ (by omega),Bool.xor_false]
    · intro x hx
      change xor _ _=false
      rw [l₁.2 _ hx,l₀.2 _ (by omega),Bool.false_xor]
    · intro x hx
      change xor _ _=false
      rw [r₁ _ hx,r₀ _ (by omega),Bool.false_xor]

/-- Isolated temporal source comparisons still have a nonperiodic stationary
    Rule 150 readout after the filter that annihilates every stripe control. -/
theorem actual_survives (P : Nat) (pos : 0<P) (k t : Nat) :
    ¬ EventuallyPeriodic (fun n=>run (iterate (lagged P) k t) n 0) := by
  obtain ⟨L,R⟩:=actual_hull P pos k t
  apply asymmetric_trace _ (t+P+k)
  constructor
  · rw [shell,L.1,R _ le_rfl]; rfl
  · intro j hj
    rw [shell,L.2 _ (by omega),R _ (by omega)]; rfl

end Rule30Submission.AncestralTest
