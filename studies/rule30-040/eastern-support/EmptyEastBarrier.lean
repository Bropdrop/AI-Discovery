import Ruliology.CellularAutomata.Rule30EtherFamilies
import Ruliology.CellularAutomata.Rule30GateTrap

namespace Rule30Submission.EmptyEastBarrier
open Ruliology.CellularAutomata Rule30PeriodTwoSideways Rule30EtherFamilies

/-- No restart of the all-white driven east can enter either of the two
prefix classes whose sampled gate alternates. -/
theorem empty_avoids_both (n : Nat) :
    ¬ (AgreesPrefix 28 (R2n n empty) R31 ∨ AgreesPrefix 24 (R2n n empty) R495) := by
  intro covered
  have gate : ∀ s, u (R2n n empty) s = (s % 2 == 1) := by
    rcases covered with h | h
    · exact u_prefix31 _ h
    · exact u_prefix495 _ h
  have shift := (u_R2n_and_not_finSupp_Psi_of_R2n n empty).1
  have first : u empty (147+n) = true := (shift 147).symm.trans (gate 147)
  have next : u empty (147+n+2) = true := by
    rw [show 147+n+2=149+n by omega]
    exact (shift 149).symm.trans (gate 149)
  rcases Rule30GateTrap.u_empty_gaps (147+n) (by omega) first with h | h
  · rw [h.2.1] at next; contradiction
  · rw [h.2.1] at next; contradiction

end Rule30Submission.EmptyEastBarrier
