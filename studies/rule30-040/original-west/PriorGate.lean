import Alternating
import SampleSchedule

namespace Rule30Submission.PriorGate
open Rule30Submission.AlternatingReturn

/-- The archived nonperiodic 3-or-5 gate, whose schedule has finite-strip
realizations, fails the original-seed finite return for all late launches. -/
theorem no_return_after_182 (S i j e : Nat) (late : 182≤S) (ij : i<j) (phase : e≤1) :
    ¬ ∀ s<S+2*j+e, interleave Rule30Submission.SampleSchedule.gate (2*i+e+s)=
      interleave Rule30Submission.SampleSchedule.gate (2*j+e+s) :=
  bounded_overlap_obstruction _ Rule30Submission.SampleSchedule.limited S i j e (by omega) ij phase

end Rule30Submission.PriorGate
