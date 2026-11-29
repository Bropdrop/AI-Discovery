import Ruliology.CellularAutomata.Rule30WordRotation

/-!
# Cyclic parsing of a binary block alphabet

This file assumes the macro-family exclusion; it does not import or assert any
mixed-clock certificate.  It proves that excluding all nonempty macro words in
`{AA, AB, B}` excludes all nonempty block words in `{A, B}`.  The two blocks may
be arbitrary Boolean lists.

A word containing `B` is rotated immediately after one occurrence of `B`, then
parsed into the three macros.  An all-`A` word is written twice and parsed into
`AA` macros.  All transients remain existential and unbounded.
-/

namespace Rule30Submission.CyclicParsing

open Ruliology.CellularAutomata
open Rule30StripCertificates

/-- A true token denotes `A`; a false token denotes `B`. -/
def block (A B : List Bool) : Bool → List Bool
  | true => A
  | false => B

/-- The macro alphabet is indexed by `0 = AA`, `1 = AB`, `2 = B`. -/
def macroWord (A B : List Bool) : Nat → List Bool
  | 0 => A ++ A
  | 1 => A ++ B
  | 2 => B
  | _ => []

/-- Every block word ending in `B` has a nonempty parse into the three macros. -/
theorem parse_ending_B (A B : List Bool) :
    ∀ xs : List Bool, ∃ ms : List Nat,
      ms ≠ [] ∧ (∀ m ∈ ms, m < 3) ∧
      ms.flatMap (macroWord A B) = (xs ++ [false]).flatMap (block A B)
  | [] => by
      refine ⟨[2], by simp, by simp, ?_⟩
      simp [macroWord, block]
  | false :: xs => by
      obtain ⟨ms, hn, hv, he⟩ := parse_ending_B A B xs
      refine ⟨2 :: ms, by simp, ?_, ?_⟩
      · simpa using And.intro (by decide : 2 < 3) hv
      · simp [macroWord, block, he]
  | true :: [] => by
      refine ⟨[1], by simp, by simp, ?_⟩
      simp [macroWord, block]
  | true :: false :: xs => by
      obtain ⟨ms, hn, hv, he⟩ := parse_ending_B A B xs
      refine ⟨1 :: ms, by simp, ?_, ?_⟩
      · simpa using And.intro (by decide : 1 < 3) hv
      · simp [macroWord, block, he, List.append_assoc]
  | true :: true :: xs => by
      obtain ⟨ms, hn, hv, he⟩ := parse_ending_B A B xs
      refine ⟨0 :: ms, by simp, ?_, ?_⟩
      · simpa using And.intro (by decide : 0 < 3) hv
      · simp [macroWord, block, he, List.append_assoc]

/- The following core proof is the proof of `eventuallyWord_twice` in the
official kit's Rule30SevenNineReset.lean.  Keeping it local avoids importing an
unrelated seven/nine-gap certificate.  No statement or proof step is changed. -/
private theorem eventuallyWord_twice {w : List Bool} (h : EventuallyWord w) :
    EventuallyWord (w ++ w) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun t ht => ?_⟩
  rw [hT t ht]
  rcases Nat.eq_zero_or_pos w.length with hz | hp
  · simp [List.length_eq_zero_iff.mp hz]
  · have hl : (w ++ w).length = 2 * w.length := by simp; omega
    rw [hl]
    have hm : (t - T) % (2 * w.length) % w.length = (t - T) % w.length :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
    have hlt : (t - T) % (2 * w.length) < 2 * w.length := Nat.mod_lt _ (by omega)
    by_cases hi : (t - T) % (2 * w.length) < w.length
    · rw [← hm, Nat.mod_eq_of_lt hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    · have hge : w.length ≤ (t - T) % (2 * w.length) := by omega
      rw [← hm, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]

private theorem all_A_double (A B : List Bool) (n : Nat) :
    (List.replicate n 0).flatMap (macroWord A B) =
      (List.replicate n true).flatMap (block A B) ++
        (List.replicate n true).flatMap (block A B) := by
  have tokens : (List.replicate n [true, true]).flatten =
      List.replicate n true ++ List.replicate n true := by
    change (List.replicate n (List.replicate 2 true)).flatten = _
    rw [List.flatten_replicate_replicate, List.replicate_append_replicate, Nat.mul_two]
  calc
    (List.replicate n 0).flatMap (macroWord A B) =
        (List.replicate n [true, true]).flatten.flatMap (block A B) := by
      rw [List.flatten_eq_flatMap, List.flatMap_assoc]
      simp [List.flatMap_replicate, macroWord, block]
    _ = _ := by rw [tokens, List.flatMap_append]

/-- An assumed exclusion of the macro alphabet excludes the entire binary
block alphabet.  In particular, this theorem covers every cyclic arrangement
and every number of blocks, with no bound on the transient. -/
theorem excludes_binary_of_excludes_macros (A B : List Bool)
    (exclude : ∀ ms : List Nat, ms ≠ [] → (∀ m ∈ ms, m < 3) →
      ¬ EventuallyWord (ms.flatMap (macroWord A B)))
    (xs : List Bool) (nonempty : xs ≠ []) :
    ¬ EventuallyWord (xs.flatMap (block A B)) := by
  intro hw
  by_cases hasB : false ∈ xs
  · obtain ⟨p, q, hpq⟩ := List.append_of_mem hasB
    have rotated : EventuallyWord ((q ++ p ++ [false]).flatMap (block A B)) := by
      have h : EventuallyWord
          ((p ++ [false]).flatMap (block A B) ++ q.flatMap (block A B)) := by
        simpa [hpq, List.flatMap_append, List.append_assoc] using hw
      have hr := (Rule30WordRotation.eventuallyWord_swap_iff_and_seed
        Rule30Realization.seed 0 ((p ++ [false]).flatMap (block A B))
        (q.flatMap (block A B))).2.mp h
      simpa [List.flatMap_append, List.append_assoc] using hr
    obtain ⟨ms, hn, hv, he⟩ := parse_ending_B A B (q ++ p)
    exact exclude ms hn hv (he ▸ rotated)
  · have hx : xs = List.replicate xs.length true := List.eq_replicate_of_mem
      (fun b hb => by cases b <;> simp_all)
    have hlen : xs.length ≠ 0 := by simpa using nonempty
    have doubled := eventuallyWord_twice hw
    have he := all_A_double A B xs.length
    rw [← hx] at he
    exact exclude (List.replicate xs.length 0) (by simpa using hlen)
      (by simp) (he ▸ doubled)

end Rule30Submission.CyclicParsing
