
-- Names for lemmas already proved in the preserved RULE30-005 source.
namespace Rule30Submission.Refinement.Bridge
open Rule30Submission.AncestralRigidity
open Ruliology.CellularAutomata
abbrev Often := Refinement.Often
theorem compact {A : Nat → Prop} (seq : Nat → Stream) (h : Often A) :
    ∃ b, ∀ n, Often (fun i => A i ∧ Fits (seq i) b n) := compact_subsequence seq h
theorem finiteChoice {α : Type} (s : List α) (p : α → Nat → Prop)
    (h : Often (fun t => ∃ i∈s, p i t)) : ∃ i∈s, Often (p i) := finite_choice s p h
theorem centerLimit {b z : Stream} {k : Nat} (h : AllCheap b (k+1))
    (ap : ¬Rule30Jen.EventuallyPeriodic b) (c : ∀ n, Often (fun i => Fits (tail b i) z n)) :
    AllCheap z k := lower_limit h ap c
theorem centerBlack {b : Stream} {k : Nat} (h : b 0=true) (c : AllCheap b k) :
    Often (fun t => b t=true) := black_often h c
theorem lineFin (s : List Int) : Rule30PeriodTwoSideways.FinConfig (line s) := line_fin s
theorem repeatEP {b : Stream} {i j : Nat} (h : i<j) (eq : tail b i=tail b j) :
    Rule30Jen.EventuallyPeriodic b := repeat_gives_ep h eq
theorem actualBudget (t : Nat) : Budget (fromAge t) (2*t+1) := actual_budget t
end Rule30Submission.Refinement.Bridge
