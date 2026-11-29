import EasternSharedRay

namespace Rule30Submission.EasternJointControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- Consecutive launch sites west two through east two. -/
def slice (a : Nat) := [cell a (-2),cell a (-1),cell a 0,cell a 1,cell a 2]
/-- Consecutive center observations at ages a through a+2. -/
def trace (a : Nat) := [cell a 0,cell (a+1) 0,cell (a+2) 0]

private def packed (t : Nat) (p : Int) := (Rule30Window.row 41 t).testBit (p+41).toNat
private theorem site (t : Nat) (ht : t≤41) (p : Int) (hp : -41≤p) : cell t p=packed t p := by
  have bit:=Rule30Window.row_testBit 41 t ht (p+41).toNat
  simpa [packed,Int.toNat_of_nonneg (show 0≤p+41 by omega)] using bit.symm

/-- Dropping the black-middle orientation fails even for one genuine
singleton and equally spaced launch times. In each short pair the first
difference is west two and east one. The outside rows disagree at east two.
Both clocks nevertheless agree through the common deadline. -/
theorem white_middle :
    slice 35=[false,true,true,true,true] ∧
    slice 37=[true,true,true,false,false] ∧
    slice 39=[false,true,true,true,false] ∧
    trace 35=[true,false,true] ∧ trace 37=[true,false,true] ∧ trace 39=[true,false,true] := by
  unfold slice trace
  repeat first | rw [site _ (by decide) _ (by decide)]
  decide +kernel

end Rule30Submission.EasternJointControl
