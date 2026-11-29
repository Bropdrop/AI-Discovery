import AncestralSymmetric
import ShearObserver

namespace Rule30Submission.LiveFilter
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission SourceMemory AncestralSymmetric AncestralTest

/-- Exact price of applying the symmetric filter in a continuously forced evolution. -/
theorem correction (v q : Nat → Field)
    (law : ∀ t x,v (t+1) x=xor (L (v t) x) (q t x)) (t : Nat) (x : Int) :
    balanced v t x=xor (xor (v t x) (v (t+2) x)) (Scale.response q 2 (t+2) x) := by
  let w := v (t+2)
  have step : v (t+3)=add (L w) (q (t+2)) := funext (law (t+2))
  have next : v (t+4) x=xor (L (L w) x) (Scale.response q 2 (t+2) x) := by
    rw [show t+4=t+3+1 by omega,law,step,NestTransfer.block]
    exact (by decide : ∀ a b c d e f g : Bool,
      xor (xor (xor a d) (xor (xor b e) (xor c f))) g =
        xor (xor a (xor b c)) (xor g (xor d (xor e f)))) _ _ _ _ _ _ _
  have side : xor (w (x-2)) (w (x+2))=xor (L (L w) x) (w x) := by
    simp [L,three,show x-1-1=x-2 by omega,show x+1+1=x+2 by omega,
      Bool.xor_left_comm,Bool.xor_comm]
  change xor (xor (v (t+4) x) (v t x)) (xor (w (x-2)) (w (x+2)))=_
  rw [next,side]
  exact (by decide : ∀ a b c d : Bool,xor (xor (xor a b) c) (xor a d)=xor (xor c d) b) _ _ _ _

/-- Under center silence the entire driven reading is the single two-tick
    source correction. It contains both older and newly injected bonds. -/
theorem silent (P T : Nat) (rep : ∀ t≥T,cell (t+P) 0=cell t 0) (t : Nat) (late_ : T≤t) :
    balanced (Synthesis.discrepancy P) t 0=Scale.response (lagged P) 2 (t+2) 0 := by
  rw [correction _ _ (ShearObserver.forced P)]
  have white (a : Nat) (h : T≤a) : Synthesis.discrepancy P a 0=false := by
    rw [Synthesis.discrepancy,rep _ h,Bool.xor_self]
  simp only [white t late_,white (t+2) (by omega),Bool.false_xor]

end Rule30Submission.LiveFilter
