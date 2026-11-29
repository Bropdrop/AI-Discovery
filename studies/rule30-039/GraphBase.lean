import Ruliology.CellularAutomata.Rule30Jen
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.GraphLock

abbrev EP := Ruliology.CellularAutomata.Rule30Jen.EventuallyPeriodic

/-- A length-n loop emits its n source labels. Values after n are immaterial. -/
def Loop {V : Type} (edge : V → V → Prop) (x : V) (n : Nat) (q : Nat → V) : Prop :=
  q 0 = x ∧ q n = x ∧ ∀ i, i < n → edge (q i) (q (i+1))

/-- All equal-length returns to any one vertex agree on all their emitted labels. -/
def Agree {V : Type} (edge : V → V → Prop) (label : V → Bool) : Prop :=
  ∀ x n (q r : Nat → V), Loop edge x n q → Loop edge x n r →
    ∀ i, i < n → label (q i) = label (r i)

/-- Each one-sided infinite execution is observed through its own ultimately periodic word. -/
def Lock {V : Type} (edge : V → V → Prop) (label : V → Bool) : Prop :=
  ∀ q : Nat → V, (∀ i, edge (q i) (q (i+1))) → EP (fun i => label (q i))

end Rule30Submission.GraphLock
