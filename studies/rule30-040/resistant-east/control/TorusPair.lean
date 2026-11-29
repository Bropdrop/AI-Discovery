import PeriodTenControl
import Ruliology.CellularAutomata.Rule30GateTrap

namespace Rule30Submission.TorusPair
open Ruliology.CellularAutomata Rule30Ether Rule30Realization
open Rule30Submission.PeriodTenControl

private def slice (t : Nat) := rowOf (fun s p => field s (p:Int)) t 0 16

set_option maxRecDepth 13000 in
set_option maxHeartbeats 0 in
/-- Every white pulse of the archived alternating 155-by-10 orbit has both
first reflected bits black. The next western bit is white and the next eastern
bit is black. Its sixteen eastern cells are in the actual official trap. -/
theorem recurrent (n : Nat) :
    let t := 9+10*n
    slice t ∈ Rule30GateTrap.trap ∧
    (∀ i : Fin 5, evol (field 0) (t+2*i.val) 1 = decide (i.val=0)) ∧
    evol (field 0) t 0 = false ∧
    evol (field 0) t (-7) = true ∧ evol (field 0) t 6 = true ∧
    evol (field 0) t (-8) = false ∧ evol (field 0) t 7 = true := by
  dsimp only
  have eq (d : Nat) (p : Int) : field (9+10*n+d) p = field (9+d) p := by
    simp only [field,show (9+10*n+d)%10=(9+d)%10 by omega]
  have here (p : Int) : field (9+10*n) p=field 9 p := by simpa using eq 0 p
  have snap : slice (9+10*n)=slice 9 := by
    unfold slice rowOf
    apply Rule30Ether.seg_congr
    intro i hi; apply here
  rw [snap]
  simp only [PeriodTenControl.orbit,eq,here]
  decide +kernel

end Rule30Submission.TorusPair
