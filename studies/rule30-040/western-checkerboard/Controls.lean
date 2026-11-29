import Patch
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.CheckerboardControls

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize Rule30Realization
open Rule30BlackRunErosion (alt)
open Rule30Submission.WesternCheckerboard

set_option maxRecDepth 30000 in
/-- In the kit's packed singleton row, east is increasing bit index. -/
private theorem twelve_bits : ∀ j : Fin 12,
    (Rule30Window.row 5144 5144).testBit (5131 + j.val) = decide (j.val % 2 = 1) := by
  decide +kernel

/-- The actual row agrees with the checkerboard on sites -13 through -2. -/
theorem singleton_patch : Patch seed 5144 (-13) (-2) := by
  intro p lower upper
  let j : Fin 12 := ⟨(p+13).toNat, by omega⟩
  have pos : ((5131+j.val : Nat) : Int) - ((5144 : Nat) : Int) = p := by dsimp [j]; omega
  have value := Rule30Window.row_testBit 5144 5144 (by decide) (5131+j.val)
  rw [pos] at value
  rw [evol_seed, ←value, twelve_bits j]
  unfold alt
  by_cases even : p%2 = 0
  · rw [decide_eq_true even, decide_eq_true (show j.val%2=1 by dsimp [j]; omega)]
  · rw [decide_eq_false even, decide_eq_false (show j.val%2≠1 by dsimp [j]; omega)]

/-- The patch forces five black readings starting at age 5153. -/
theorem five_black : ∀ n : Nat, n ≤ 4 → center (5153+n) = true := by
  intro n hn
  have forced := reach_center seed 5144 1 4 (by decide) singleton_patch n hn
  rw [evol_seed] at forced
  exact forced

/-- The protecting update at a black endpoint distinguishes Rule 30 from Rule 150. -/
theorem rule150_edge :
    (∀ east : Bool, rule false true east = true) ∧
    xor (xor false true) false = true ∧ xor (xor false true) true = false := by decide

/-- The infinite checkerboard has every required patch and a permanently black center.
The recurrent white readings used in the lag witness are specific to its singleton input. -/
theorem periodic_control :
    (∀ L : Nat, ∃ a k : Nat, 0 < k ∧ Patch alt a (-(9 * (k : Int) + L)) (-(2 * (k : Int)))) ∧
    ∀ n : Nat, evol alt n 0 = true := by
  have initial {lo hi : Int} : Patch alt 0 lo hi := fun _ _ _ => rfl
  constructor
  · intro L
    exact ⟨0, 1, by decide, initial⟩
  · intro n
    have run := reach_center alt 0 0 (n+1) (by omega) initial n (by omega)
    simpa using run

end Rule30Submission.CheckerboardControls
