import BoundedDFAComparison
import Mathlib.SetTheory.Cardinal.Finite

/-! A distinguishing-word bound that counts only reachable state pairs. -/

namespace GovernedDiscovery.BoundedDFAComparison
open Computability
universe u v
variable {α : Type u} {σ τ : Type v}

/-- A state is reachable from the given start by some finite input. -/
def Reachable (M : DFA α σ) := {q : σ // ∃ w : List α, M.eval w=q}

instance (M : DFA α σ) [Finite σ] : Finite (Reachable M) :=
  Finite.of_injective Subtype.val Subtype.val_injective

def restrictReachable (M : DFA α σ) : DFA α (Reachable M) where
  start := ⟨M.start,[],rfl⟩
  step q a := ⟨M.step q.val a,by
    obtain ⟨w,hw⟩ := q.property
    exact ⟨w++[a],by rw [DFA.eval_append_singleton,hw]⟩⟩
  accept := {q | q.val ∈ M.accept}

private theorem eval_restricted (M : DFA α σ) (w : List α) :
    ((restrictReachable M).eval w).val=M.eval w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    simp only [DFA.eval_append_singleton]
    exact congrArg (fun s => M.step s a) ih

/-- Every word has a representative ending in the same state of length
strictly below the number of reachable states, even if the DFA has more states. -/
theorem short_reachable (M : DFA α σ) [Finite (Reachable M)] (w : List α) :
    ∃ u : List α, u.length<Nat.card (Reachable M) ∧ M.eval u=M.eval w := by
  classical
  let _ := Fintype.ofFinite (Reachable M)
  obtain ⟨u,hu,he⟩ := short_representative (restrictReachable M) (restrictReachable M).start w
  refine ⟨u,by simpa [Nat.card_eq_fintype_card] using hu,?_⟩
  rw [←eval_restricted M u,←eval_restricted M w]
  exact congrArg Subtype.val he

private theorem eval_pair_reachable (M : DFA α σ) (N : DFA α τ) (s : σ) (t : τ) (w : List α) :
    (M.inter N).evalFrom (s,t) w = (M.evalFrom s w,N.evalFrom t w) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a) (N.step t a)

/-- Equivalence needs only the reachable pair count, and thus remains valid
for ambient nonfinite state types whenever their reachable pairs are finite. -/
theorem accepts_eq_iff_reachable (M : DFA α σ) (N : DFA α τ) [Finite (Reachable (M.inter N))] :
    M.accepts=N.accepts ↔ ∀ w : List α, w.length<Nat.card (Reachable (M.inter N)) →
      (w∈M.accepts ↔ w∈N.accepts) := by
  constructor
  · intro h w _
    rw [h]
  · intro h
    ext w
    obtain ⟨u,hu,e⟩ := short_reachable (M.inter N) w
    change (M.inter N).evalFrom (M.start,N.start) u=(M.inter N).evalFrom (M.start,N.start) w at e
    rw [eval_pair_reachable,eval_pair_reachable,Prod.mk.injEq] at e
    simpa only [DFA.mem_accepts,DFA.eval,e.1,e.2] using h u hu

#print axioms short_reachable
#print axioms accepts_eq_iff_reachable
end GovernedDiscovery.BoundedDFAComparison
