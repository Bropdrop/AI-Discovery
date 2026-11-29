import Ruliology.CellularAutomata.Rule30RankedWords
import MixedClock
import CyclicParsing

/-!
Composing independently certified ranked blocks, then removing the macro
parsing restriction. The exact headline excludes all eventually repeating
nonempty finite words over A = 1 0^10 and B = 1^3 0^17. All transients are
arbitrary. This is a partial family exclusion, not a prize target.
-/

namespace Rule30Submission.MixedClockFamily

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes Rule30RankedWords

theorem ranked_alphabet_list (K alphabetSize : Nat)
    (macroOf : Nat → List Bool) (rank : Nat → Nat)
    (response : Nat → Nat → Nat → Bool)
    (certified : ∀ a, a < alphabetSize →
      Ranked K (fullSet K) rank (macroOf a) (response a)) :
    ∀ xs : List Nat, (∀ a ∈ xs, a < alphabetSize) →
      ∃ g, Ranked K (fullSet K) rank (xs.flatMap macroOf) g := by
  intro xs
  induction xs with
  | nil =>
      intro _
      exact ⟨fun _ _ => false, ranked_nil K (fullSet K) rank _⟩
  | cons a xs ih =>
      intro valid
      have head : a < alphabetSize := valid a (by simp)
      obtain ⟨g,hg⟩ := ih (fun b hb => valid b (by simp [hb]))
      exact ⟨_, ranked_append (certified a head) hg⟩

/-- A finite alphabet of ranked nonempty blocks excludes every eventual
repetition of every nonempty finite concatenation of those blocks. -/
theorem exclude_ranked_alphabet (K alphabetSize : Nat)
    (macroOf : Nat → List Bool) (rank : Nat → Nat)
    (response : Nat → Nat → Nat → Bool)
    (certified : ∀ a, a < alphabetSize →
      Ranked K (fullSet K) rank (macroOf a) (response a))
    (positive : ∀ a, a < alphabetSize → 0 < (macroOf a).length)
    (xs : List Nat) (nonempty : xs ≠ [])
    (valid : ∀ a ∈ xs, a < alphabetSize) :
    ¬ EventuallyWord (xs.flatMap macroOf) := by
  obtain ⟨g,hg⟩ := ranked_alphabet_list K alphabetSize macroOf rank response
    certified xs valid
  have size : 0 < (xs.flatMap macroOf).length := by
    cases xs with
    | nil => exact False.elim (nonempty rfl)
    | cons a xs =>
        have head := positive a (valid a (by simp))
        simp only [List.flatMap_cons,List.length_append]
        omega
  exact no_word_ranked K (fullSet K) 0 rank (xs.flatMap macroOf) g size
    (sub_refl _) hg

/-- Every nonempty concatenation of AA, AB, and B is excluded as an eventual
center period word of the exact singleton. -/
theorem no_eventual_macro_word (xs : List Nat) (nonempty : xs ≠ [])
    (valid : ∀ a ∈ xs, a < 3) :
    ¬ EventuallyWord (xs.flatMap MixedClock.macroWord) :=
  exclude_ranked_alphabet 14 3 MixedClock.macroWord MixedClock.rank
    MixedClock.response MixedClock.ranked_macro MixedClock.macro_nonempty
    xs nonempty valid

/-- The complete binary block family: no nonempty finite arrangement of
A = 1 0^10 and B = 1^3 0^17 can repeat forever in the singleton center after
any transient. A true token denotes A and a false token denotes B. -/
theorem no_eventual_mixed_word (xs : List Bool) (nonempty : xs ≠ []) :
    ¬ EventuallyWord
      (xs.flatMap (CyclicParsing.block MixedClock.A MixedClock.B)) := by
  apply CyclicParsing.excludes_binary_of_excludes_macros
    MixedClock.A MixedClock.B _ xs nonempty
  intro ms hn hv
  change ¬ EventuallyWord (ms.flatMap MixedClock.macroWord)
  exact no_eventual_macro_word ms hn hv

end Rule30Submission.MixedClockFamily
