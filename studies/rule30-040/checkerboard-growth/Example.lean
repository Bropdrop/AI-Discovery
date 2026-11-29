import Growth
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.CheckerboardHistory

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth

def exactWidth (f : Row) (r : Int) (n : Nat) : Bool :=
  scan f n r true && !(scan f (n+1) r true)

def readEast (f : Row) (r : Int) : List Bool → Bool
  | [] => true
  | b::bs => decide (f r=b) && readEast f (r+1) bs

/-- The eastern endpoint and width of the patch at each of five consecutive ages,
the eastern words used for every gain, and the eventual loss of this moving boundary. -/
def record (rows : Nat → Row) : Bool :=
  exactWidth (rows 5140) (-16) 2 && readEast (rows 5140) (-15) [true,false,false,false,true] &&
  exactWidth (rows 5141) (-12) 5 && readEast (rows 5141) (-11) [true,false,false,false,true] &&
  exactWidth (rows 5142) (-8) 8 && readEast (rows 5142) (-7) [true,false,false,false,true] &&
  exactWidth (rows 5143) (-4) 11 && readEast (rows 5143) (-3) [true,false,false] &&
  exactWidth (rows 5144) (-2) 12 && rows 5159 2 && rows 5159 3

private def packed (t : Nat) (r : Int) : Bool :=
  if r < -5160 then false else (Rule30Window.row 5160 t).testBit (r+5160).toNat

private theorem packed_correct (t : Nat) (ht : t ≤ 5160) : packed t = evol seed t := by
  funext r
  unfold packed
  rw [evol_seed]
  split
  next left => exact (cell_eq_false_of_lt t r (by omega)).symm
  next inside =>
    have result := Rule30Window.row_testBit 5160 t ht (r+5160).toNat
    rwa [show (((r+5160).toNat : Nat) : Int) - ((5160 : Nat) : Int) = r by omega] at result

set_option maxRecDepth 30000 in
private theorem packed_record : record packed=true := by decide +kernel

theorem singleton_record : record (evol seed)=true := by
  have h := packed_record
  unfold record at *
  rw [packed_correct 5140 (by decide), packed_correct 5141 (by decide),
      packed_correct 5142 (by decide), packed_correct 5143 (by decide),
      packed_correct 5144 (by decide), packed_correct 5159 (by decide)] at h
  exact h

/-- Forward images of the two inner sites of 0011. The immediate-gain exclusion
uses the nonlinear OR in Rule 30. Rule 150 admits the missing pair 10. -/
theorem rule150_control :
    (rule false false true, rule false true true) = (true,true) ∧
    (xor (xor false false) true, xor (xor false true) true) = (true,false) := by decide

end Rule30Submission.CheckerboardHistory
