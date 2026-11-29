import Mathlib.Computability.DFA

namespace Rule30Submission.ClockGraph

variable {Q : Type}

/-- One clock-symbol transition reads the source phase. A return to phase zero
therefore consumes a whole number of copies of the unrotated word. -/
def Edge (A : Bool → Q → Q → Prop) (w : List Bool) (s t : Fin w.length × Q) : Prop :=
  t.1.val=(s.1.val+1)%w.length ∧ A (w[s.1.val]) s.2 t.2

end Rule30Submission.ClockGraph
