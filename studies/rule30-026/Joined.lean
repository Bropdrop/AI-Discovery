import Region
import Flux
import Pivot
import Controls

namespace Rule30Submission.Joined
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Region
open Rule30Submission.MovingPoly Rule30Submission.Flux Rule30Submission.Diamond

def strip : Nat → Nat → Field
  | 0 => pairInput 19
  | k+1 => fun t => add (strip k t) (pairInput (19+(k+1)) t)

private theorem action_pair (h k t : Nat) :
    action k (paired h) t=xor (action k (Rule30Submission.EastFold.eastern h) t)
      (action k (Region.western h) t) := by
  induction k using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    change xor (action (n+1) (paired h) t) (xor (action n (paired h) (t+1)) (action n (paired h) t)) = _
    rw [ih,ih,jh]
    exact (by decide : ∀ a b c d e f : Bool,
      xor (xor a b) (xor (xor c d) (xor e f))=xor (xor a (xor c e)) (xor b (xor d f))) _ _ _ _ _ _

theorem joined (k d : Nat) (wide : k+1<d) :
    response (strip k) d (18+d) 0 = shellFlux paired 18 k (18+d) := by
  induction k with
  | zero => exact (pair_read 0 d wide).trans (action_pair _ _ _).symm
  | succ k ih =>
    rw [strip,Region.linear,ih (by omega),pair_read _ _ wide,←action_pair,shellFlux]

def seam (k t : Nat) := xor (action (k+1) (difference (19+k)) t)
  (xor (action k (difference (20+k)) (t+1)) (action k (difference (20+k)) t))

theorem corner_strip (d k : Nat) (large : 256≤d) (phase : 256∣d) (wide : k+1<d) :
    response (strip k) d (18+d) 0 = !(seam k (18+d)) := by
  have a := Rule30Submission.Pivot.asymmetry d large phase
  have h : difference 18 (18+d)=true := by
    unfold difference R D
    rw [show ((18+d:Nat):Int)-((18:Nat):Int)=(d:Int) by omega,show ((18:Nat):Int)-(18+d:Nat)= -(d:Int) by omega,Bool.xor_comm]
    exact a
  rw [joined _ _ wide,paired_boundary,h]
  exact Bool.true_xor _

theorem actual_remainder :
    response rest 512 (18+512) 0=true ∧ response rest 1280 (18+1280) 0=false := by
  rw [residual _ (by decide) (by decide),residual _ (by decide) (by decide)]
  exact ⟨congrArg Bool.not Rule30Submission.Controls.actual_512,
    congrArg Bool.not Rule30Submission.Controls.actual_1280⟩

end Rule30Submission.Joined
