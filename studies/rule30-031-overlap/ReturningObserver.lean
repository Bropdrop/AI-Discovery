import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold

namespace Rule30Submission.ReturningObserver
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen

/-- Beyond a single cutoff, every state still seen on a finite-state reading
of an infinite history is seen arbitrarily late. No determinism is required. -/
private theorem recurrent_tail {α : Type} [Finite α] (state : Nat → α) :
    ∃ A, ∀ t ≥ A, ∀ L, ∃ r ≥ L, state r = state t := by
  classical
  let _ := Fintype.ofFinite α
  let cutoff (x : α) := if h : ∃ N, ∀ r ≥ N, state r ≠ x then h.choose else 0
  refine ⟨Finset.univ.sup cutoff, ?_⟩
  intro t ht L
  by_contra! gone
  have h : ∃ N, ∀ r ≥ N, state r ≠ state t := ⟨L, gone⟩
  have le : cutoff (state t) ≤ t :=
    (Finset.le_sup (f := cutoff) (Finset.mem_univ (state t))).trans ht
  have eq : cutoff (state t) = h.choose := dite_eq_left h
  rw [eq] at le
  exact h.choose_spec t le rfl

/-- A defect at any prescribed positive lag can be selected so the entire
finite state and both unequal readings recur together arbitrarily late. -/
theorem recurrent_defect {α : Type} [Finite α] (state : Nat → α) (mask : Nat → Bool)
    (aper : ¬ EventuallyPeriodic mask) (Q H : Nat) (pos : 0 < Q) :
    ∃ t ≥ H, mask (t+Q) ≠ mask t ∧ ∀ L, ∃ r ≥ L,
      state r = state t ∧ mask r = mask t ∧ mask (r+Q) = mask (t+Q) := by
  classical
  let _ := Fintype.ofFinite α
  let both (s : Nat) := (state s, mask s, mask (s+Q))
  obtain ⟨A, recur⟩ := recurrent_tail both
  obtain ⟨t, late, ne⟩ : ∃ t ≥ max H A, mask (t+Q) ≠ mask t := by
    by_contra! agrees
    exact aper ⟨max H A, Q, pos, agrees⟩
  refine ⟨t, by omega, ne, ?_⟩
  intro L
  obtain ⟨r, hr, eq⟩ := recur t (by omega) L
  exact ⟨r, hr, congrArg Prod.fst eq,
    congrArg (fun x : α × Bool × Bool => x.2.1) eq,
    congrArg (fun x : α × Bool × Bool => x.2.2) eq⟩

/-- Two actual returning paths at one finite state carry different outputs
after their lengths are equalized by repetition. The differing offset is less
than the longer original path length. Only the paths up to their first
endpoints are asserted to occur in the original history. -/
theorem incompatible_returns {α : Type} [Finite α] (state : Nat → α)
    (mask : Nat → Bool) (aper : ¬ EventuallyPeriodic mask) (H : Nat) :
    ∃ t q h n : Nat, H ≤ t ∧ 0 < q ∧ q ≤ n ∧ n < h ∧
      state (t+q) = state t ∧ state (t+h) = state t ∧
      mask (t+n) ≠ mask (t+n%q) := by
  obtain ⟨A, returns⟩ := recurrent_tail state
  let t := max H A
  have often := returns t (by dsimp [t]; omega)
  obtain ⟨r, hr, sr⟩ := often (t+1)
  let q := r-t
  have pos : 0 < q := by dsimp [q]; omega
  obtain ⟨n, ne⟩ : ∃ n, mask (t+n) ≠ mask (t+n%q) := by
    by_contra! same
    apply aper
    refine ⟨t,q,pos,?_⟩
    intro p hp
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_assoc,same (a+q),Nat.add_mod_right,same a]
  have nq : q ≤ n := by
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at ne
    exact ne rfl
  obtain ⟨b,hb,sb⟩ := often (t+n+1)
  refine ⟨t,q,b-t,n,by dsimp [t]; omega,pos,nq,by omega,?_,?_,ne⟩
  · rwa [show t+q=r by dsimp [q]; omega]
  · rwa [show t+(b-t)=b by omega]

/-- For an arbitrary finite observer of a genuine left-bounded Rule 30 history,
a hypothetically periodic column forces two incompatible returning mask paths
at some common state beyond any given onset. -/
theorem masked_incompatible_returns {α : Type} [Finite α] (state : Nat → α)
    {x : Int → Bool} {lo : Int} (black : x lo = true)
    (west : ∀ p, p < lo → x p = false) (i : Int)
    (center : EventuallyPeriodic (fun t => evol x t i)) (H : Nat) :
    ∃ t q h n : Nat, H ≤ t ∧ 0 < q ∧ q ≤ n ∧ n < h ∧
      state (t+q) = state t ∧ state (t+h) = state t ∧
      orCol x i (t+n) ≠ orCol x i (t+n%q) :=
  incompatible_returns state _ (orCol_not_eventuallyPeriodic black west i center) H

/-- On a hypothetical periodic column of a genuine Rule 30 history with a
leftmost black cell, every finite observer actually traverses, arbitrarily
late, a returning segment containing a disagreement at the chosen lag. -/
theorem masked_return {α : Type} [Finite α] (state : Nat → α)
    {x : Int → Bool} {lo : Int} (black : x lo = true)
    (west : ∀ p, p < lo → x p = false) (i : Int)
    (center : EventuallyPeriodic (fun t => evol x t i)) (Q H : Nat) (pos : 0 < Q) :
    ∃ t r, H ≤ t ∧ t+Q < r ∧ state r = state t ∧
      orCol x i (t+Q) ≠ orCol x i t := by
  have aper := orCol_not_eventuallyPeriodic black west i center
  obtain ⟨t, ht, ne, returns⟩ := recurrent_defect state _ aper Q H pos
  obtain ⟨r, hr, same, _, _⟩ := returns (t+Q+1)
  exact ⟨t, r, ht, by omega, same, ne⟩

/-- Read the actual temporal phase and the complete word on a fixed finite
strip. The returning segment has equal endpoint phases and endpoint strips. -/
theorem phase_strip_return {x : Int → Bool} {lo : Int} (black : x lo = true)
    (west : ∀ p, p < lo → x p = false) (i left : Int) (width P Q H : Nat)
    (pPos : 0 < P) (qPos : 0 < Q) (center : EventuallyPeriodic (fun t => evol x t i)) :
    ∃ t r, H ≤ t ∧ t+Q < r ∧ r%P = t%P ∧
      (∀ j : Fin width, evol x r (left+j.val) = evol x t (left+j.val)) ∧
      orCol x i (t+Q) ≠ orCol x i t := by
  let state (t : Nat) : Fin P × (Fin width → Bool) :=
    (⟨t%P, Nat.mod_lt _ pPos⟩, fun j => evol x t (left+j.val))
  obtain ⟨t,r,ht,hr,same,ne⟩ := masked_return state black west i center Q H qPos
  exact ⟨t,r,ht,hr,congrArg (fun z : Fin P × (Fin width → Bool) => z.1.val) same,
    fun j => congrArg (fun z : Fin P × (Fin width → Bool) => z.2 j) same,ne⟩

end Rule30Submission.ReturningObserver
