import Mathlib.Computability.DFA

/-! Finite witness bounds and a bounded word search for DFA equivalence. -/

namespace GovernedDiscovery.BoundedDFAComparison
universe u v
variable {α : Type u} {σ τ : Type v}

open Computability

/-- Pigeonholing the visited states removes a nonempty loop. Iteration produces a
strictly shorter-than-cardinality word with the original endpoint. -/
theorem short_representative (M : DFA α σ) [Fintype σ] (s : σ) (w : List α) :
    ∃ u : List α, u.length < Fintype.card σ ∧ M.evalFrom s u=M.evalFrom s w := by
  by_cases short : w.length<Fintype.card σ
  · exact ⟨w,short,rfl⟩
  obtain ⟨q,a,b,c,hw,_,hb,ha,_,hc⟩ :=
    M.evalFrom_split (s:=s) (x:=w) (by omega) rfl
  have decrease : (a++c).length<w.length := by
    have pos : 0<b.length := List.length_pos_iff.mpr hb
    simp only [hw,List.length_append]
    omega
  obtain ⟨u,hu,e⟩ := short_representative M s (a++c)
  exact ⟨u,hu,e.trans (by rw [M.evalFrom_of_append,ha,hc])⟩
termination_by w.length
decreasing_by exact decrease

private theorem eval_pair (M : DFA α σ) (N : DFA α τ) (s : σ) (t : τ) (w : List α) :
    (M.inter N).evalFrom (s,t) w = (M.evalFrom s w,N.evalFrom t w) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a) (N.step t a)

/-- Two automata over a common alphabet agree exactly when their finite tests
of length strictly below the product of the state counts all agree. -/
theorem accepts_eq_iff_bounded (M : DFA α σ) (N : DFA α τ) [Fintype σ] [Fintype τ] :
    M.accepts=N.accepts ↔ ∀ w : List α, w.length < Fintype.card σ * Fintype.card τ →
      (w∈M.accepts ↔ w∈N.accepts) := by
  constructor
  · intro h w _
    rw [h]
  · intro h
    ext w
    obtain ⟨u,hu,eu⟩ := short_representative (M.inter N) (M.start,N.start) w
    rw [eval_pair,eval_pair,Prod.mk.injEq] at eu
    have agree := h u (by simpa only [Fintype.card_prod] using hu)
    simpa only [DFA.mem_accepts,DFA.eval,eu.1,eu.2] using agree

/-- All words shorter than the bound, generated from a supplied alphabet. -/
def wordsBelow (letters : List α) : ℕ → List (List α)
  | 0 => []
  | n+1 => [] :: letters.flatMap fun a => (wordsBelow letters n).map (a::·)

theorem mem_wordsBelow (letters : List α) (allLetters : ∀ a, a ∈ letters) (w : List α) (n : ℕ) :
    w ∈ wordsBelow letters n ↔ w.length<n := by
  induction n generalizing w with
  | zero => simp [wordsBelow]
  | succ n ih =>
    cases w with
    | nil => simp [wordsBelow]
    | cons a w => simp [wordsBelow,ih,allLetters]

/-- Returns a distinguishing word, or none if the two automata are equivalent.
The alphabet list and the accepting-state predicates are computational inputs. -/
def counterexample (M : DFA α σ) (N : DFA α τ) [Fintype σ] [Fintype τ]
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (letters : List α) :
    Option (List α) :=
  (wordsBelow letters (Fintype.card σ * Fintype.card τ)).find? fun w =>
    decide (¬(M.eval w∈M.accept ↔ N.eval w∈N.accept))

theorem counterexample_none_iff (M : DFA α σ) (N : DFA α τ) [Fintype σ] [Fintype τ]
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (letters : List α)
    (allLetters : ∀ a, a∈letters) :
    counterexample M N letters = none ↔ M.accepts=N.accepts := by
  rw [accepts_eq_iff_bounded, counterexample, List.find?_eq_none]
  simp only [mem_wordsBelow letters allLetters,decide_eq_true_eq,not_not,DFA.mem_accepts]

theorem counterexample_some_sound (M : DFA α σ) (N : DFA α τ) [Fintype σ] [Fintype τ]
    [DecidablePred (· ∈ M.accept)] [DecidablePred (· ∈ N.accept)] (letters : List α)
    (allLetters : ∀ a, a∈letters) {w : List α} (h : counterexample M N letters=some w) :
    w.length<Fintype.card σ * Fintype.card τ ∧ ¬(w∈M.accepts ↔ w∈N.accepts) := by
  unfold counterexample at h
  refine ⟨(mem_wordsBelow letters allLetters w _).mp (List.mem_of_find?_eq_some h),?_⟩
  change ¬(M.eval w∈M.accept ↔ N.eval w∈N.accept)
  exact of_decide_eq_true (List.find?_some (p:=fun u => decide (¬(M.eval u∈M.accept ↔ N.eval u∈N.accept))) h)

#print axioms accepts_eq_iff_bounded
#print axioms counterexample_none_iff
#print axioms counterexample_some_sound
end GovernedDiscovery.BoundedDFAComparison
