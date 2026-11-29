import GateBarrier
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.DelayedGateExample
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EasternFront Rule30Submission.EasternRay Rule30Submission.GateBarrier

private def packed (t : Nat) (x : Int) : Bool :=
  if x < -(t:Int) then false else (Rule30Window.row t t).testBit (x+t).toNat

private theorem site (t : Nat) (x : Int) : cell t x=packed t x := by
  by_cases hx : x< -(t:Int)
  · simp [packed,hx,cell_eq_false_of_lt t x hx]
  · simp only [packed,ite_eq_right hx,Rule30Window.row_testBit t t (Nat.le_refl t),
      Int.toNat_of_nonneg (by omega : 0≤x+t),add_sub_cancel_right]

private theorem launch (a : Nat) : ∀t p,evol (cell a) t p=cell (a+t) p := by
  intro t
  induction t with
  | zero => simp [evol]
  | succ t ih => intro p; rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

private def driver : Half := fun t j => packed (20+t) j

private theorem driver_eq : half (cell 20) 0=driver := by
  funext t j
  simp [half,driver,launch,site]

/-- The eastern fork starts two sites nearer. Two closed gates at site 3
and a later closed gate at site 1 still prevent an on-time compensation. -/
theorem singleton_rows :
    Timing.westAt (cell 20) (cell 31) 0 0 9 ∧
    First (half (cell 20) 0) (half (cell 31) 0) 0 7 ∧
    (List.range 9).map (depth (half (cell 20) 0) 6)=[6,5,4,3,3,3,2,1,1] := by
  constructor
  · constructor
    · intro j h
      have w : ∀s : Fin 9, packed 20 (-(s.val:Int))=packed 31 (-(s.val:Int)) := by decide +kernel
      simpa [evol,site] using w ⟨j,h⟩
    · simpa [evol,site] using (by decide +kernel : packed 20 (-9)≠packed 31 (-9))
  · constructor
    · refine ⟨by decide,?_,?_⟩
      · intro j h
        have e : ∀s : Fin 7, packed 20 s.val=packed 31 s.val := by decide +kernel
        simpa [half,evol,site] using e ⟨j,h⟩
      · simpa [half,evol,site] using (by decide +kernel : packed 20 7≠packed 31 7)
    · rw [driver_eq];decide +kernel

/-- The mismatch at 29 and 40 follows from the one-background moving barrier. -/
theorem deadline :
    (∀s≤8,cell (20+s) 0=cell (31+s) 0) ∧ cell 29 0≠cell 40 0 := by
  have data_:=singleton_rows
  have stall : 0 < depth (half (cell 20) 0) 6 8 := by rw [driver_eq];decide +kernel
  have r:=missed_deadline (cell 20) (cell 31) 0 8 6 data_.1
    (fun j hj=>by simpa [half,evol] using data_.2.1.2.1 j (by omega)) stall
  simpa only [launch] using r

end Rule30Submission.DelayedGateExample
