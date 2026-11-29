import Synthesis
import JointTaps
import AncestralTest

namespace Rule30Submission.ShearObserver
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission Synthesis SourceMemory AncestralTest

theorem square (v : Nat → Int → Bool) (t : Nat) (x : Int) :
    defect (defect v) t x=xor (v (t+2) x) (v t (x-2)) := by
  simp only [defect,show x-1-1=x-2 by omega]
  exact (by decide : ∀ a b c : Bool, xor (xor a b) (xor b c)=xor a c) _ _ _

theorem forced (P t : Nat) (x : Int) :
    discrepancy P (t+1) x=xor (L (discrepancy P t) x) (lagged P t x) := by
  simp only [discrepancy,lagged,L,three,Q,show t+1+P=t+P+1 by omega,cell]
  exact (by decide : ∀ a b c d e f : Bool, xor (rule a b c) (rule d e f)=
    xor (xor (xor a d) (xor (xor b e) (xor c f))) (xor (b && c) (e && f))) _ _ _ _ _ _

/-- The separating operator commutes with the *driven* evolution, including
    every genuine future emission. -/
theorem driven (P t : Nat) (x : Int) :
    defect (defect (discrepancy P)) (t+1) x =
      xor (L (defect (defect (discrepancy P)) t) x) (defect (defect (lagged P)) t x) := by
  simp only [square,show t+1+2=t+2+1 by omega,forced P (t+2),forced P t,
    L,three,show x-2-1=x-1-2 by omega,show x-2+1=x+1-2 by omega,
    Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]

private theorem reflect_lag (P : Nat) (pos : 0<P) (x : Int)
    (per : EventuallyPeriodic (fun t=>discrepancy P t x)) :
    EventuallyPeriodic (fun t=>cell t x) := by
  let op (w : Fin P→Bool) (v : Bool) := xor v (w ⟨0,pos⟩)
  apply JointTaps.highest (F:=op) _ (fun t=>cell t x)
  · have eqn : JointTaps.highestRead P op (fun t=>cell t x) = fun t=>discrepancy P t x := by
      funext t
      simp [JointTaps.highestRead,op,discrepancy]
    rwa [eqn]
  · intro w
    change xor true (w _)≠xor false (w _)
    cases w ⟨0,pos⟩ <;> decide

/-- At a hypothetically periodic center the squared defect reads a provably
    nonperiodic stream: a lag difference on column -2. Spatial transport is
    necessary even at this single site. -/
theorem late_read (P T : Nat) (pos : 0<P)
    (rep : ∀t≥T,cell (t+P) 0=cell t 0) :
    (∀t≥T,defect (defect (discrepancy P)) t 0=discrepancy P t (-2)) ∧
    ¬EventuallyPeriodic (fun t=>defect (defect (discrepancy P)) t 0) := by
  have read (t : Nat) (late_ : T≤t) :
      defect (defect (discrepancy P)) t 0=discrepancy P t (-2) := by
    rw [square]
    have z : discrepancy P (t+2) 0=false := by
      rw [discrepancy,rep _ (by omega),Bool.xor_self]
    rw [z,Bool.false_xor,zero_sub]
  refine ⟨read,?_⟩
  rintro ⟨S,k,pk,h⟩
  have other : EventuallyPeriodic (fun t=>discrepancy P t (-2)) := by
    refine ⟨max S T,k,pk,?_⟩
    intro t ht
    change discrepancy P (t+k) (-2)=discrepancy P t (-2)
    rw [←read (t+k) (by omega),←read t (by omega)]
    exact h _ (by omega)
  exact jen 0 (-2) (by decide) ⟨⟨T,P,pos,rep⟩,reflect_lag P pos _ other⟩

end Rule30Submission.ShearObserver
