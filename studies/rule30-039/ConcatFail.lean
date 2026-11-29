import StripLiftWitness
import ControlLockTables

namespace Rule30Submission.ConcatFail
open StripClock GraphLock

/-- Even at one fixed physical strip width the regular language of nonempty
locking words is not closed under concatenation. -/
theorem exists_nonclosed :
    ∃ u v : List Bool,u≠[] ∧ v≠[] ∧ Lock (edge 5 u) (label 5 u) ∧
      Lock (edge 5 v) (label 5 v) ∧ ¬Lock (edge 5 (u++v)) (label 5 (u++v)) :=
  ⟨_,_,by decide,by decide,LockTables.locking_00000011,LockTables.locking_01111111,
    StripLiftWitness.failed_composition⟩

end Rule30Submission.ConcatFail
