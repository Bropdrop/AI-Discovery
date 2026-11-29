import EastFold
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.Live21
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.EastFold

-- The official period-256 theorem reaches depth 23, including both actual bond cells.
theorem live (d : Nat) (hd : 256∣d) : eastern 21 (18+d+1)=true := by
  have clock (j : Nat) (h : j≤22) : Per j 256 :=
    per_mono_all (j:=22) per_23 j h
  obtain ⟨q,rfl⟩ := hd
  have clock_iter (j : Nat) (h : j≤22) : R j (19+256*q)=R j 19 := by
    induction q with
    | zero => simp
    | succ q ih => rw [show 19+256*(q+1)=(19+256*q)+256 by omega,clock j h,ih]
  have bits (t : Nat) : eastern 21 t=(R 21 t && R 20 t) := by
    simp only [eastern,Q,R, show (t:Int)-(21:Nat)+1=(t:Int)-(20:Nat) by omega]
  rw [show 18+256*q+1=19+256*q by omega,bits,clock_iter 21 (by decide),clock_iter 20 (by decide)]
  change (cell 19 (((17:Nat):Int)-(19:Nat)) && cell 19 (((18:Nat):Int)-(19:Nat)))=true
  rw [←Rule30Window.row_testBit 19 19 (by decide) 17,←Rule30Window.row_testBit 19 19 (by decide) 18]
  decide +kernel

end Rule30Submission.Live21
