import Growth
import Ruliology.CellularAutomata.Rule30Diagonals

namespace Rule30Submission.CheckerboardWall

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30Realization
open Rule30Submission.CheckerboardGrowth

/-- Depth zero is the low bit and is always black. -/
def clock (phase j : Nat) : Bool :=
  ([1,7,25,47,17,55,9,63] : List Nat).getD phase 0 |>.testBit j

private theorem clock_step : ∀ q : Fin 8,
    clock q.val 0=true ∧ clock ((q.val+1)%8) 1 = !clock q.val 1 ∧
    ∀ k : Fin 4, clock ((q.val+1)%8) (k.val+2) =
      xor (clock q.val (k.val+2)) (clock q.val (k.val+1) || clock q.val k.val) := by decide

theorem right_six (t j : Nat) (small : j ≤ 5) : R j t = clock (t%8) j := by
  induction t generalizing j with
  | zero =>
    have initial : ∀ k : Fin 6, R k.val 0 = clock 0 k.val := by decide +kernel
    exact initial ⟨j,by omega⟩
  | succ t ih =>
    have nextPhase : (t+1)%8 = (t%8+1)%8 := by omega
    have transition := clock_step ⟨t%8,by omega⟩
    cases j with
    | zero => exact (R_zero _).trans (clock_step ⟨(t+1)%8,by omega⟩).1.symm
    | succ j =>
      cases j with
      | zero =>
        rw [R_one_succ, ih 1 (by decide), nextPhase]
        exact transition.2.1.symm
      | succ j =>
        rw [R_step, ih (j+2) (by omega), ih (j+1) (by omega), ih j (by omega), nextPhase]
        exact (transition.2.2 ⟨j,by omega⟩).symm

/-- At every age the singleton forbids four alternating cells with a black
endpoint two sites behind its right edge. -/
theorem forbids_edge_patch (t : Nat) :
    ¬Matches (evol seed t) 4 ((t : Int)-2) true := by
  intro h
  simp only [Matches, scan, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true, Bool.not_false,
    and_true, evol_seed] at h
  obtain ⟨v2,v3,v4,v5⟩ := h
  rw [show (t : Int)-2-1=(t : Int)-3 by omega] at v3 v4 v5
  rw [show (t : Int)-3-1=(t : Int)-4 by omega] at v4 v5
  rw [show (t : Int)-4-1=(t : Int)-5 by omega] at v5
  change R 2 t=true at v2
  change R 3 t=false at v3
  change R 4 t=true at v4
  change R 5 t=false at v5
  rw [right_six t 2 (by decide)] at v2
  rw [right_six t 3 (by decide)] at v3
  rw [right_six t 4 (by decide)] at v4
  rw [right_six t 5 (by decide)] at v5
  have forbidden : ∀ q : Fin 8, ¬(clock q.val 2=true ∧ clock q.val 3=false ∧
      clock q.val 4=true ∧ clock q.val 5=false) := by decide
  exact forbidden ⟨t%8,by omega⟩ ⟨v2,v3,v4,v5⟩

end Rule30Submission.CheckerboardWall
