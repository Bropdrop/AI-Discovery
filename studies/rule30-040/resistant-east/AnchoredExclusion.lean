import RejectClock
import SampleSchedule
import ActualEntry
import WidthNineteen

namespace Rule30Submission.AnchoredExclusion
open Ruliology.CellularAutomata Rule30Jen Rule30Ether Rule30StripCertificates
  Rule30PeriodTwoSideways Rule30PeriodTwoCoupled
open Rule30Submission.ActualEntry Rule30Submission.RejectClock Rule30Submission.SampleSchedule

/-- With the exact empty-eastern prefix at age 293, no choice of the exterior
can realize any of the coded orders from age 345 when 44 sites obey Rule 30. -/
theorem no_coded_order (y : Nat → Nat → Bool)
    (seed : ∀ i, i < 44 → y 0 i = (13093530026247 : Nat).testBit i)
    (step : ∀ t i, i < 44 → y (t+1) i = rule
      (if i=0 then decide (t%2=1) else y t (i-1)) (y t i) (y t (i+1)))
    (f : Nat → Bool) :
    ¬ (∀ n, y (52+2*n) 0 = tile (f (n/23)) (n%23)) := by
  intro follows
  have one := forced y seed step
  have at21 := follows 21
  change y 94 0 = tile (f 0) 21 at at21
  have zero : ∀ b : Bool, tile b 21 = false := by decide
  rw [one,zero] at at21
  contradiction

/-- The exact gate from the empty eastern seed itself contradicts every
order in this coding at the same stationary white-phase sample. -/
theorem empty_eliminates_all_orders (f : Nat → Bool) :
    u empty 193 ≠ tile (f 0) 21 := by
  rw [actual_disagrees.1]
  cases f 0 <;> decide

end Rule30Submission.AnchoredExclusion
