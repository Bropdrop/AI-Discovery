import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! When does power-series support determine its values? -/

namespace GovernedDiscovery.SupportAndValues

open PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The ordinary indices at which a power series has a nonzero coefficient. -/
def coefficientSupport (F : PowerSeries R) : Set ℕ := {n | coeff n F ≠ 0}

/-- Support is injective on all power series exactly when every nonzero scalar equals one. -/
theorem support_injective_iff [Nontrivial R] :
    Function.Injective (coefficientSupport (R := R)) ↔ ∀ a : R, a ≠ 0 → a = 1 := by
  constructor
  · intro inj a ha
    have hs : coefficientSupport (C a) = coefficientSupport (C (1 : R)) := by
      ext n
      cases n <;> simp [coefficientSupport, coeff_C, ha]
    have eq := congrArg (coeff 0) (inj hs)
    simpa using eq
  · intro binary F G h
    ext n
    have hs : coeff n F ≠ 0 ↔ coeff n G ≠ 0 := Set.ext_iff.mp h n
    by_cases hf : coeff n F = 0
    · have hg : coeff n G = 0 := by by_contra hg; exact hs.mpr hg hf
      exact hf.trans hg.symm
    · exact (binary _ hf).trans (binary _ (hs.mp hf)).symm

/-- In characteristic two with exactly two scalars, power-series support determines all values. -/
theorem zmod_two_support_injective :
    Function.Injective (coefficientSupport (R := ZMod 2)) := support_injective_iff.mpr (by decide)

/-- The series X + aX² + a²X³ + …, defined without division. -/
noncomputable def geometric (a : R) : PowerSeries R :=
  X * mk (fun n => a ^ n)

@[simp] theorem coeff_geometric_zero (a : R) : coeff 0 (geometric a) = 0 :=
  coeff_zero_X_mul _

@[simp] theorem coeff_geometric_succ (a : R) (n : ℕ) :
    coeff (n + 1) (geometric a) = a ^ n := by
  rw [geometric, coeff_succ_X_mul, coeff_mk]

/-- The normalized linear polynomial 1+aY. -/
noncomputable def multiplier (a : R) : Polynomial R :=
  1 + Polynomial.C a * Polynomial.X

@[simp] theorem multiplier_constant (a : R) : (multiplier a).coeff 0 = 1 := by
  simp [multiplier]

theorem multiplier_injective : Function.Injective (multiplier (R := R)) := by
  intro a b h
  have eq := congrArg (fun P : Polynomial R => P.coeff 1) h
  simpa [multiplier, Polynomial.coeff_one] using eq

/-- The generating equation for each geometric series, literally evaluated as a polynomial. -/
theorem geometric_equation (a : R) :
    geometric a = X * (multiplier a).eval₂ C (geometric a) := by
  have ev : (multiplier a).eval₂ C (geometric a) = 1 + C a * geometric a := by
    simp [multiplier, Polynomial.eval₂_add, Polynomial.eval₂_mul]
  rw [ev]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_geometric_succ, coeff_succ_X_mul, map_add, coeff_C_mul]
    cases n with
    | zero => simp
    | succ n => simp [coeff_one, pow_succ, mul_comm]

/-- The normalized geometric equation determines a unique series over the base semiring. -/
theorem geometric_unique (a : R) (F : PowerSeries R)
    (hF : F = X * (multiplier a).eval₂ C F) : F = geometric a := by
  have step (G : PowerSeries R) (h : G = X * (multiplier a).eval₂ C G) (n : ℕ) :
      coeff (n+1) G = coeff n 1 + a * coeff n G := by
    have eq := congrArg (coeff (n+1)) h
    simpa only [multiplier, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, coeff_succ_X_mul,
      map_add, coeff_C_mul] using eq
  ext n
  induction n with
  | zero =>
    have e := congrArg (coeff 0) hF
    simpa using e
  | succ n ih =>
    rw [step F hF, step (geometric a) (geometric_equation a), ih]

/-- The support of a geometric solution records precisely which successive powers vanish. -/
theorem same_support_iff_powers (a b : R) :
    coefficientSupport (geometric a) = coefficientSupport (geometric b) ↔
    ∀ k : ℕ, (a ^ k = 0 ↔ b ^ k = 0) := by
  constructor
  · intro h k
    have eq := Set.ext_iff.mp h (k+1)
    simpa [coefficientSupport] using not_congr eq
  · intro h
    ext n
    cases n with
    | zero => simp [coefficientSupport]
    | succ n => simpa [coefficientSupport] using not_congr (h n)

/-- A first zero power of exponent e gives exactly the finite support {1,...,e}. -/
theorem geometric_nilpotent_support (a : R) (e : ℕ)
    (hz : a ^ e = 0) (hn : ∀ k < e, a ^ k ≠ 0) :
    coefficientSupport (geometric a) = Set.Icc 1 e := by
  ext n
  cases n with
  | zero => simp [coefficientSupport]
  | succ k =>
    by_cases hk : k < e
    · simp [coefficientSupport, hn k hk, Nat.succ_le_iff.mpr hk]
    · have he : e ≤ k := by omega
      have hpow : a ^ k = 0 := by
        calc
          a ^ k = a ^ ((k-e)+e) := by rw [Nat.sub_add_cancel he]
          _ = 0 := by rw [pow_add, hz, mul_zero]
      simp [coefficientSupport, hpow, show ¬k+1 ≤ e by omega]

/-- The coefficient at degree two recovers the scalar parameter. -/
theorem geometric_injective : Function.Injective (geometric (R := R)) := by
  intro a b h
  have eq := congrArg (coeff 2) h
  simpa only [show (2 : ℕ) = 1+1 by rfl, coeff_geometric_succ, pow_one] using eq

/-- No nilpotent power is possible for a unit, even in a ring with zero divisors. -/
theorem unit_geometric_support [Nontrivial R] {a : R} (ha : IsUnit a) :
    coefficientSupport (geometric a) = {n | 0 < n} := by
  ext n
  cases n <;> simp [coefficientSupport, (ha.pow _).ne_zero]

/-- Distinct units give geometric series and normalized polynomial multipliers that
differ, although all positive coefficients in both series are nonzero. -/
theorem unit_counterexample [Nontrivial R] {a b : R} (ha : IsUnit a) (hb : IsUnit b)
    (hab : a ≠ b) :
    coefficientSupport (geometric a) = coefficientSupport (geometric b) ∧
    geometric a ≠ geometric b ∧ multiplier a ≠ multiplier b :=
  ⟨(unit_geometric_support ha).trans (unit_geometric_support hb).symm,
   fun h => hab (geometric_injective h), fun h => hab (multiplier_injective h)⟩

/-- Modulo any integer at least three, the parameters +1 and −1 witness the failure,
including composite moduli. Both series satisfy their normalized polynomial equations. -/
theorem zmod_counterexample (m : ℕ) (hm : 2 < m) :
    coefficientSupport (geometric (1 : ZMod m)) = coefficientSupport (geometric (-1 : ZMod m)) ∧
    geometric (1 : ZMod m) ≠ geometric (-1 : ZMod m) ∧
    multiplier (1 : ZMod m) ≠ multiplier (-1 : ZMod m) := by
  let : Fact (1 < m) := ⟨by omega⟩
  let : Fact (2 < m) := ⟨hm⟩
  exact unit_counterexample isUnit_one isUnit_neg_one (Ne.symm ZMod.neg_one_ne_one)

/-- A finite-support counterexample using two nonunits in a ring with zero divisors.
Both series have precisely three nonzero coefficients. -/
theorem zmod_eight_nilpotent_example :
    coefficientSupport (geometric (2 : ZMod 8)) = Set.Icc 1 3 ∧
    coefficientSupport (geometric (6 : ZMod 8)) = Set.Icc 1 3 ∧
    geometric (2 : ZMod 8) ≠ geometric (6 : ZMod 8) ∧
    multiplier (2 : ZMod 8) ≠ multiplier (6 : ZMod 8) := by
  have small (k : ℕ) (hk : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  have two := geometric_nilpotent_support (2 : ZMod 8) 3 (by decide) (by
    intro k hk; rcases small k hk with rfl | rfl | rfl <;> decide)
  have six := geometric_nilpotent_support (6 : ZMod 8) 3 (by decide) (by
    intro k hk; rcases small k hk with rfl | rfl | rfl <;> decide)
  have neq : (2 : ZMod 8) ≠ 6 := by decide
  exact ⟨two, six, fun h => neq (geometric_injective h), fun h => neq (multiplier_injective h)⟩

/-- Among the positive integer moduli, support is injective exactly for 1 and 2. -/
theorem positive_modulus_classification (m : ℕ) (hm : 0 < m) :
    Function.Injective (coefficientSupport (R := ZMod m)) ↔ m ≤ 2 := by
  constructor
  · intro inj
    by_contra! larger
    obtain ⟨hs, neq, _⟩ := zmod_counterexample m larger
    exact neq (inj hs)
  · intro small
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · intro F G _
      exact Subsingleton.elim F G
    · exact zmod_two_support_injective

/-- This includes modulus zero, for which Mathlib's ZMod is the integer ring. -/
theorem zmod_support_injective_iff (m : ℕ) :
    Function.Injective (coefficientSupport (R := ZMod m)) ↔ (m = 1 ∨ m = 2) := by
  cases m with
  | zero =>
    have examplePair := unit_counterexample (R := ZMod 0) isUnit_one isUnit_neg_one
      (by decide : (1 : ZMod 0) ≠ -1)
    constructor
    · intro h
      exact (examplePair.2.1 (h examplePair.1)).elim
    · rintro (h | h) <;> omega
  | succ m =>
    rw [positive_modulus_classification (m+1) (by omega)]
    omega

#print axioms support_injective_iff
#print axioms zmod_two_support_injective
#print axioms geometric_equation
#print axioms geometric_unique
#print axioms same_support_iff_powers
#print axioms geometric_nilpotent_support
#print axioms zmod_eight_nilpotent_example
#print axioms unit_counterexample
#print axioms zmod_counterexample
#print axioms positive_modulus_classification
#print axioms zmod_support_injective_iff

end GovernedDiscovery.SupportAndValues
