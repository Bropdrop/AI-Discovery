import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30Prize
import Mathlib.Tactic

namespace Rule30Submission.BoundaryRule
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- The final boundary cell in a free two-tick strip step. -/
def output (a b c e e' : Bool) :=
  rule (rule a b c) (rule b c e) e'

/-- Exact lift by one further eastern cell for two ticks. The original middle
boundary reading and final boundary reading are both retained. Changes to the
two free bits that leave those readings alone are permitted. -/
theorem two_tick_lift (a b c e e' : Bool) :
    (∃ E F : Bool, rule b c E = rule b c e ∧
      rule (rule a b c) (rule b c E) (rule c E F) = output a b c e e') ↔
    (b = true → c = false → output a b c e e' = a) := by
  decide +revert +kernel

/-- The actual five-cell update copies its far western input when the two
cells immediately west of and at the boundary are black and white. -/
theorem copy (a d f : Bool) :
    rule (rule a true false) (rule true false d) (rule false d f) = a := by
  decide +revert +kernel

/-- The same law on the exact infinite-line Rule 30 evolution, at any age,
from every starting row. -/
theorem copy_in_orbit (x : Int → Bool) (t : Nat) (p : Int)
    (black : evol x t (p-1) = true) (white : evol x t p = false) :
    evol x (t+2) p = evol x t (p-2) := by
  simp only [evol,show p-1-1=p-2 by omega,show p-1+1=p by omega,
             show p+1-1=p by omega,show p+1+1=p+2 by omega,black,white]
  apply copy

private def additive (l c r : Bool) := xor (xor l c) r

/-- For Rule 150 the same black-white pair retains the far eastern input as
an extra XOR. For f=true this contradicts the Rule 30 copy law. -/
theorem rule150_control (a d f : Bool) :
    additive (additive a true false) (additive true false d) (additive false d f) = xor a f := by
  decide +revert +kernel

end Rule30Submission.BoundaryRule
