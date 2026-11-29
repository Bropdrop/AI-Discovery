import Ruliology.CellularAutomata.Rule30GateTrap
import SampleSchedule

namespace Rule30Submission.ActualEntry
open Ruliology.CellularAutomata Rule30StripCertificates Rule30Ether Rule30PeriodTwoCoupled
  Rule30PeriodTwoSideways Rule30GateTrap
open Rule30Submission.SampleSchedule

private def packed : Nat → Nat
  | 0 => 0
  | t+1 =>
    let r := packed t
    ((r <<< 1) ||| (altCol t).toNat) ^^^ (r ||| (r >>> 1))

private theorem realization (t : Nat) (i : Nat) :
    (packed t).testBit i = drv altCol empty t (i+1) := by
  induction t generalizing i with
  | zero => simp [packed,drv,empty]
  | succ t ih =>
    change _ = Rule30Jen.rule (drv altCol empty t i) (drv altCol empty t (i+1)) (drv altCol empty t (i+2))
    simp only [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Rule30StripCertificates.testBit_toNat,Rule30Jen.rule]
    cases i with
    | zero => simp [ih,drv_col0]
    | succ i =>
      simp only [Nat.succ_ne_zero,decide_false,Bool.false_and,Bool.or_false,
        show i+1≥1 by omega,decide_true,Bool.true_and,Nat.add_sub_cancel,
        show 1+(i+1)=i+1+1 by omega,ih]

private theorem window (w : Nat) :
    rowOf (drv altCol empty) 293 0 w = seg (fun i => (packed 293).testBit i) w := by
  unfold rowOf
  apply seg_congr
  intro i _
  simpa only [Nat.zero_add] using (realization 293 i).symm

set_option maxRecDepth 7000 in
/-- The exact empty eastern half on sites 1 through 18 at tick 293. -/
theorem actual_row : rowOf (drv altCol empty) 293 0 18 =
    seg (fun i => (49415 : Nat).testBit i) 18 := by
  rw [window]
  decide +kernel

set_option maxRecDepth 7000 in
theorem actual_row_19 : rowOf (drv altCol empty) 293 0 19 =
    seg (fun i => (311559 : Nat).testBit i) 19 := by
  rw [window]
  decide +kernel

set_option maxRecDepth 7000 in
theorem actual_row_44 : rowOf (drv altCol empty) 293 0 44 =
    seg (fun i => (13093530026247 : Nat).testBit i) 44 := by
  rw [window]
  decide +kernel

set_option maxRecDepth 7000 in
/-- The whole genuine empty east and the synthetic 18-column continuation
already have different stationary outputs at white sample 193. -/
theorem actual_disagrees : u empty 193 = true ∧ gate (193-172) = false := by
  refine ⟨?_,by decide +kernel⟩
  change drv altCol empty 387 1 = true
  rw [←realization 387 0]
  decide +kernel

end Rule30Submission.ActualEntry
