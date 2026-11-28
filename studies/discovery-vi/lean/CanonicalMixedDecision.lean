import FiniteExceptionDFA

/-! A guarded comparison. Positive canonical words can be used without assigning
semantic meaning to noncanonical inputs, and zero can be checked separately. -/
namespace GovernedDiscovery.MixedCRT
open BoundedDFAComparison PowerSeries

private instance decideActive {p : ℕ} {σ : Type} (M : DFA (Fin p) σ) (E : Finset ℕ)
    [DecidablePred (·∈M.accept)] : DecidablePred (·∈(activeWithExceptions M E).accept) :=
  fun s => inferInstanceAs (Decidable (s.1∈M.accept ∨ hasValue s.2 0))

private instance decideInter {α σ τ : Type} (M : DFA α σ) (N : DFA α τ)
    [DecidablePred (·∈M.accept)] [DecidablePred (·∈N.accept)] :
    DecidablePred (·∈(M.inter N).accept) :=
  fun s => inferInstanceAs (Decidable (s.1∈M.accept ∧ s.2∈N.accept))

def distinguishingWord {q : ℕ} {σ τ κ : Type} [Fintype σ] [Fintype τ] [Fintype κ]
    (active : DFA (Fin q) σ) (model : DFA (Fin q) τ) (canonical : DFA (Fin q) κ)
    [DecidablePred (·∈active.accept)] [DecidablePred (·∈model.accept)]
    [DecidablePred (·∈canonical.accept)] (E : Finset ℕ) (letters : List (Fin q)) :
    Option (List (Fin q)) :=
  counterexample ((activeWithExceptions active E).inter canonical) (model.inter canonical) letters

/-- With verified local series, local cutoffs and an encoding of the requested domain,
no returned distinguishing word is equivalent to exact composite support on that domain. -/
theorem distinguishingWord_none_iff {m q : ℕ} (hm : m≠0) (hq : q∈m.primeFactors)
    (A : PowerSeries (ZMod m)) (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ)
    (correct : ∀ p ∈ m.primeFactors,∀ n,test p n=true ↔ coeff n (map (reduction m p) A)≠0)
    (bounded : ∀ p ∈ m.primeFactors.erase q,∀ n,test p n=true → n<cut p)
    {σ τ κ : Type} [Fintype σ] [Fintype τ] [Fintype κ]
    (active : DFA (Fin q) σ) (model : DFA (Fin q) τ) (canonical : DFA (Fin q) κ)
    [DecidablePred (·∈active.accept)] [DecidablePred (·∈model.accept)]
    [DecidablePred (·∈canonical.accept)] (letters : List (Fin q)) (allLetters : ∀ a,a∈letters)
    (V : List (Fin q) → ℕ) (vnil : V []=0) (vcons : ∀ a w,V (a::w)=a.val+q*V w)
    (domain target : ℕ → Prop)
    (coverage : ∀ n, domain n ↔ ∃ w ∈ canonical.accepts,V w=n)
    (active_ok : ∀ w ∈ canonical.accepts,w∈active.accepts ↔ test q (V w)=true)
    (model_ok : ∀ w ∈ canonical.accepts,w∈model.accepts ↔ target (V w)) :
    distinguishingWord active model canonical (exceptions (m.primeFactors.erase q) test cut) letters = none ↔
      ∀ n,domain n → (coeff n A≠0 ↔ target n) := by
  let E := exceptions (m.primeFactors.erase q) test cut
  have hw w (hc : w∈canonical.accepts) :
      w∈(activeWithExceptions active E).accepts ↔ coeff (V w) A≠0 := by
    rw [accepts_activeWithExceptions (Nat.pos_of_mem_primeFactors hq) active E V vnil vcons,
      active_ok w hc,support_eq_union_exceptions hm hq A test cut correct bounded]
  rw [distinguishingWord,counterexample_none_iff _ _ letters allLetters,DFA.accepts_inter,DFA.accepts_inter]
  constructor
  · intro h n hn
    obtain ⟨w,hc,rfl⟩ := (coverage n).mp hn
    have hl := Set.ext_iff.mp h w
    change (_ ∧ w∈canonical.accepts ↔ _ ∧ w∈canonical.accepts) at hl
    have hel : w∈(activeWithExceptions active E).accepts ↔ w∈model.accepts := by
      exact ⟨fun ha => (hl.mp ⟨ha,hc⟩).1,fun hm => (hl.mpr ⟨hm,hc⟩).1⟩
    exact (hw w hc).symm.trans (hel.trans (model_ok w hc))
  · intro h
    ext w
    change (_ ∧ w∈canonical.accepts ↔ _ ∧ w∈canonical.accepts)
    by_cases hc : w∈canonical.accepts
    · simp only [hc,and_true]
      exact (hw w hc).trans ((h (V w) ((coverage _).mpr ⟨w,hc,rfl⟩)).trans (model_ok w hc).symm)
    · simp only [hc,and_false]

#print axioms distinguishingWord_none_iff
end GovernedDiscovery.MixedCRT
