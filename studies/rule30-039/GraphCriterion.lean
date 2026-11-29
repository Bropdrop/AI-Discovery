import GraphSufficient
import GraphNecessary

namespace Rule30Submission.GraphLock

/-- Exact criterion for locking of the observable along every infinite path of
any finite directed graph. The period and transient may depend on the path. -/
theorem criterion {V : Type} [Fintype V] (edge : V → V → Prop) (label : V → Bool) :
    Lock edge label ↔ Agree edge label := ⟨necessary edge label,sufficient edge label⟩

end Rule30Submission.GraphLock
