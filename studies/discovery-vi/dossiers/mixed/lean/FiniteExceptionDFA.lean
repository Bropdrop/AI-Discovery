import MixedCRT
import BoundedDFAComparison
import Mathlib.Data.Fintype.Powerset

/-! A finite arithmetic exception set as an explicit little-endian digit automaton. -/
namespace GovernedDiscovery.MixedCRT
open PowerSeries

/-- The numbers in a state are exactly the feasible remaining quotients. -/
abbrev ExceptionState (B : ℕ) := Finset (Fin B)

def hasValue {B : ℕ} (S : ExceptionState B) (n : ℕ) : Prop := n ∈ S.image Fin.val

instance {B : ℕ} (S : ExceptionState B) (n : ℕ) : Decidable (hasValue S n) :=
  inferInstanceAs (Decidable (n ∈ S.image Fin.val))

def exceptionDFA (p B : ℕ) (E : Finset ℕ) : DFA (Fin p) (ExceptionState B) where
  start := Finset.univ.filter fun a => a.val ∈ E
  step S a := Finset.univ.filter fun k => hasValue S (a.val+p*k.val)
  accept := {S | hasValue S 0}

private theorem below {B n : ℕ} {S : ExceptionState B} (h : hasValue S n) : n<B := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact i.isLt

theorem step_value (p B : ℕ) (hp : 0<p) (E : Finset ℕ) (S : ExceptionState B)
    (a : Fin p) (n : ℕ) :
    hasValue ((exceptionDFA p B E).step S a) n ↔ hasValue S (a.val+p*n) := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hk).2
  · intro h
    have low := below h
    have hle := Nat.le_mul_of_pos_left n hp
    have hn : n<B := by omega
    exact Finset.mem_image.mpr ⟨⟨n,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem start_value (p B : ℕ) (E : Finset ℕ) (bound : ∀ n ∈ E,n<B) (n : ℕ) :
    hasValue (exceptionDFA p B E).start n ↔ n∈E := by
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hk).2
  · intro h
    exact Finset.mem_image.mpr ⟨⟨n,bound n h⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

/-- Works with padded expansions too. The supplied value function uses the project's digit order. -/
theorem accepts_exceptions (p B : ℕ) (hp : 0<p) (E : Finset ℕ) (bound : ∀ n ∈ E,n<B)
    (V : List (Fin p) → ℕ) (vnil : V []=0) (vcons : ∀ a w,V (a::w)=a.val+p*V w)
    (w : List (Fin p)) : w ∈ (exceptionDFA p B E).accepts ↔ V w∈E := by
  have hw (S : ExceptionState B) (u : List (Fin p)) :
      hasValue ((exceptionDFA p B E).evalFrom S u) 0 ↔ hasValue S (V u) := by
    induction u generalizing S with
    | nil => simp only [DFA.evalFrom_nil,vnil]
    | cons a t ih => rw [DFA.evalFrom_cons,ih,step_value p B hp E,vcons]
  exact (hw _ w).trans (start_value p B E bound (V w))

def exceptionBound (E : Finset ℕ) : ℕ := E.sup id+1

theorem lt_exceptionBound {E : Finset ℕ} {n : ℕ} (hn : n∈E) : n<exceptionBound E :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)

def activeWithExceptions {p : ℕ} {σ : Type} (active : DFA (Fin p) σ) (E : Finset ℕ) :=
  active.union (exceptionDFA p (exceptionBound E) E)

theorem accepts_activeWithExceptions {p : ℕ} (hp : 0<p) {σ : Type}
    (active : DFA (Fin p) σ) (E : Finset ℕ)
    (V : List (Fin p) → ℕ) (vnil : V []=0) (vcons : ∀ a w,V (a::w)=a.val+p*V w)
    (w : List (Fin p)) :
    w ∈ (activeWithExceptions active E).accepts ↔ w ∈ active.accepts ∨ V w∈E := by
  rw [activeWithExceptions,DFA.accepts_union]
  change (w∈active.accepts ∨ w∈(exceptionDFA p (exceptionBound E) E).accepts) ↔ _
  rw [accepts_exceptions p _ hp E (fun _ => lt_exceptionBound) V vnil vcons]

/-- Once the indexed local DFA correctness and foreign bounds are supplied, the composite
support has a single active-base word recognizer. Any target represented on the same
surjective word encoding can be compared with that recognizer. -/
theorem mixed_language_iff {m q : ℕ} (hm : m≠0) (hq : q∈m.primeFactors)
    (A : PowerSeries (ZMod m)) (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ)
    (correct : ∀ p ∈ m.primeFactors,∀ n,test p n=true ↔ coeff n (map (reduction m p) A)≠0)
    (bounded : ∀ p ∈ m.primeFactors.erase q,∀ n,test p n=true → n<cut p)
    {σ τ : Type} (active : DFA (Fin q) σ) (model : DFA (Fin q) τ)
    (V : List (Fin q) → ℕ) (vnil : V []=0) (vcons : ∀ a w,V (a::w)=a.val+q*V w)
    (onto : Function.Surjective V) (target : ℕ → Prop)
    (active_ok : ∀ w,w∈active.accepts ↔ test q (V w)=true)
    (model_ok : ∀ w,w∈model.accepts ↔ target (V w)) :
    (∀ n, coeff n A≠0 ↔ target n) ↔
      (activeWithExceptions active (exceptions (m.primeFactors.erase q) test cut)).accepts =
      model.accepts := by
  let E := exceptions (m.primeFactors.erase q) test cut
  have hw w : w∈(activeWithExceptions active E).accepts ↔ coeff (V w) A ≠ 0 := by
    rw [accepts_activeWithExceptions (Nat.pos_of_mem_primeFactors hq) active E V vnil vcons,
      active_ok,support_eq_union_exceptions hm hq A test cut correct bounded]
  constructor
  · intro h
    ext w
    exact (hw w).trans ((h (V w)).trans (model_ok w).symm)
  · intro h n
    obtain ⟨w,rfl⟩ := onto n
    exact (hw w).symm.trans ((Set.ext_iff.mp h w).trans (model_ok w))

#print axioms accepts_exceptions
#print axioms mixed_language_iff
end GovernedDiscovery.MixedCRT
