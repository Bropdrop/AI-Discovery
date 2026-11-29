import Interior
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.InteriorWitness

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth (Row scan)
open Rule30Submission.FiniteGrowth (marker)
open Rule30Submission.InteriorGains (word wordA extra)

private def packed (t : Nat) (r : Int) : Bool :=
  if r < -7230 then false else (Rule30Window.row 7230 t).testBit (r+7230).toNat

private theorem packed_correct (t : Nat) (ht : t ≤ 7230) : packed t = evol seed t := by
  funext r
  unfold packed
  rw [evol_seed]
  split
  next left => exact (cell_eq_false_of_lt t r (by omega)).symm
  next inside =>
    have result := Rule30Window.row_testBit 7230 t ht (r+7230).toNat
    rwa [show (((r+7230).toNat : Nat) : Int) - ((7230 : Nat) : Int) = r by omega] at result

def exactWidth (f : Row) (x : Int) (n : Nat) : Bool :=
  scan f n x true && !(scan f (n+1) x true)

/-- Identical ten-cell terminal readings, distinct preceding triples, and
a separate three-gain trajectory terminating at the fixed site −2. -/
def record (rows : Nat → Row) : Bool :=
  decide (word (rows 1537) 10 4 = wordA) && decide (word (rows 6841) 10 4 = wordA) &&
  rows 1537 (-6) && rows 6841 (-6) &&
  decide (word (rows 1536) 3 (-7) = [false,true,true]) &&
  decide (word (rows 6840) 3 (-7) = extra) &&
  exactWidth (rows 7220) (-14) 1 && decide (word (rows 7220) 5 (-9) = marker) &&
  exactWidth (rows 7221) (-10) 4 && decide (word (rows 7221) 5 (-5) = marker) &&
  exactWidth (rows 7222) (-6) 7 && decide (word (rows 7222) 5 (-1) = marker) &&
  exactWidth (rows 7223) (-2) 10

set_option maxRecDepth 40000 in
private theorem packed_record : record packed=true := by decide +kernel

theorem singleton_record : record (evol seed)=true := by
  have h := packed_record
  unfold record at *
  rw [packed_correct 1537 (by decide), packed_correct 6841 (by decide),
      packed_correct 1536 (by decide), packed_correct 6840 (by decide),
      packed_correct 7220 (by decide), packed_correct 7221 (by decide),
      packed_correct 7222 (by decide), packed_correct 7223 (by decide)] at h
  exact h

end Rule30Submission.InteriorWitness
