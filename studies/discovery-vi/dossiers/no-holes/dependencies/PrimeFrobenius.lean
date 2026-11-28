import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import PointedCoefficients

/-!
# Integer power series with a pointed prime-power congruence

The multiplication and exponentiation below are the usual operations of Mathlib's
formal power series ring. The correction term is an arbitrary integer power
series, including at degree zero.
-/

namespace GeneralizedParity

open PowerSeries

/-- Reduce every integer coefficient modulo `p`. -/
noncomputable def reduceSeries (p : ℕ) : PowerSeries ℤ →+* PowerSeries (ZMod p) :=
  PowerSeries.map (Int.castRingHom _)

@[simp] theorem coeff_reduceSeries (p n : ℕ) (A : PowerSeries ℤ) :
    coeff n (reduceSeries p A) = ((coeff n A : ℤ) : ZMod p) := rfl

/-- Two integral series have equal reductions exactly when their difference has
an integral coefficientwise quotient by `p`. -/
theorem integral_correction_iff (p : ℕ) (A B : PowerSeries ℤ) :
    (∃ E : PowerSeries ℤ, A = B + p • E) ↔ reduceSeries p A = reduceSeries p B := by
  constructor
  · rintro ⟨E, rfl⟩
    apply PowerSeries.ext
    intro n
    rw [coeff_reduceSeries, coeff_reduceSeries, map_add, map_nsmul, nsmul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
  · intro h
    have divisible (n : ℕ) : (p : ℤ) ∣ coeff n A - coeff n B := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      rw [Int.cast_sub, sub_eq_zero]
      exact congrArg (coeff n) h
    choose e he using divisible
    refine ⟨PowerSeries.mk e, PowerSeries.ext fun n => ?_⟩
    rw [map_add, map_nsmul, coeff_mk, nsmul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (he n)

/-- The integral series having coefficient one at the base-p repunit indices
and zero elsewhere. Its reduction is a canonical representative. -/
noncomputable def repunitLift (p : ℕ) : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun n => if ∃ k, n = repunitIndex p k then 1 else 0

section Prime
variable (p : ℕ) [Fact p.Prime]

/-- Frobenius raises all exponents by the substitution `X ↦ X^p`. -/
theorem prime_pow_eq_expand (B : PowerSeries (ZMod p)) :
    B ^ p = PowerSeries.expand p (Fact.out : p.Prime).ne_zero B := by
  have hf : frobenius (ZMod p) p = RingHom.id _ := Subsingleton.elim _ _
  change B ^ p = MvPowerSeries.expand p _ B
  simpa only [hf, MvPowerSeries.map_id, RingHom.id_apply] using
    (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod p) (f := B)
      p (Fact.out : p.Prime).ne_zero).symm

theorem prime_pow_eq_subst (B : PowerSeries (ZMod p)) :
    B ^ p = PowerSeries.subst (X ^ p) B := by
  rw [prime_pow_eq_expand, PowerSeries.expand_apply]

/-- The exact coefficient formula for the p-fold Cauchy power, reduced modulo p. -/
theorem integral_pow_coeff (A : PowerSeries ℤ) (n : ℕ) :
    ((coeff n (A ^ p) : ℤ) : ZMod p) = if p ∣ n then ((coeff (n / p) A : ℤ) : ZMod p) else 0 := by
  rw [← coeff_reduceSeries, map_pow, prime_pow_eq_expand, PowerSeries.coeff_expand]
  simp only [coeff_reduceSeries]

/-- Equality in the ring of reduced series is equivalent to existence of the
unrestricted integer correction term. -/
theorem prime_equation_iff_reduced (A : PowerSeries ℤ) :
    (∃ E : PowerSeries ℤ, A = 1 + X * A ^ p + p • E) ↔
      reduceSeries p A = 1 + X * PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (reduceSeries p A) := by
  rw [integral_correction_iff]
  simp only [reduceSeries, map_add, map_one, map_mul, PowerSeries.map_X, map_pow,
    prime_pow_eq_expand]

/-- Equality of power series in the dilation equation is equivalent to its
constant and successor coefficient identities. -/
theorem reduced_equation_iff_recurrence (B : PowerSeries (ZMod p)) :
    (B = 1 + X * PowerSeries.expand p (Fact.out : p.Prime).ne_zero B) ↔
      coeff 0 B = 1 ∧
        ∀ n : ℕ, coeff (n + 1) B = if p ∣ n then coeff (n / p) B else 0 := by
  constructor
  · intro h
    constructor
    · simpa only [map_add, coeff_zero_one, coeff_zero_X_mul, add_zero] using
        congrArg (coeff 0) h
    · intro n
      simpa only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul, PowerSeries.coeff_expand] using congrArg (coeff (n + 1)) h
  · rintro ⟨h₀, hs⟩
    apply PowerSeries.ext
    rintro (_ | n)
    · simpa only [map_add, coeff_zero_one, coeff_zero_X_mul, add_zero] using h₀
    · simpa only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul, PowerSeries.coeff_expand] using hs n

/-- An integral correction exists exactly for the specified residue pattern at
all repunit indices and their complement. -/
theorem prime_equation_iff_residues (A : PowerSeries ℤ) :
    (∃ E : PowerSeries ℤ, A = 1 + X * A ^ p + p • E) ↔
      ∀ n : ℕ, ((∃ k, n = repunitIndex p k) → ((coeff n A : ℤ) : ZMod p) = 1) ∧
        ((¬ ∃ k, n = repunitIndex p k) → ((coeff n A : ℤ) : ZMod p) = 0) := by
  rw [prime_equation_iff_reduced, reduced_equation_iff_recurrence]
  let b (n : ℕ) := coeff n (reduceSeries p A)
  constructor
  · rintro ⟨h₀, hs⟩
    exact coeff_values (Fact.out : p.Prime).pos b h₀ hs
  · exact recurrence_of_coeff_values (Fact.out : p.Prime).pos b

/-- The entire integral solution class consists of the binary-valued repunit
series plus arbitrary multiples of p. -/
theorem prime_equation_iff_lift (A : PowerSeries ℤ) :
    (∃ E : PowerSeries ℤ, A = 1 + X * A ^ p + p • E) ↔
      ∃ F : PowerSeries ℤ, A = repunitLift p + p • F := by
  classical
  rw [prime_equation_iff_residues, integral_correction_iff]
  constructor
  · intro values
    apply PowerSeries.ext
    intro n
    by_cases inside : ∃ k, n = repunitIndex p k
    · simpa [repunitLift, inside] using (values n).1 inside
    · simpa [repunitLift, inside] using (values n).2 inside
  · intro eq n
    have hn := congrArg (coeff n) eq
    constructor
    · intro inside
      simpa [repunitLift, inside] using hn
    · intro outside
      simpa [repunitLift, outside] using hn

/-- The nonzero coefficients modulo p are exactly at the indices `n` for which
`(p - 1)n + 1` is a power of `p`. -/
theorem prime_nondivisibility_iff_power (A E : PowerSeries ℤ)
    (h : A = 1 + X * A ^ p + p • E) (n : ℕ) :
    (¬ (p : ℤ) ∣ coeff n A) ↔ ∃ k, (p - 1) * n + 1 = p ^ k := by
  have values := (prime_equation_iff_residues p A).1 ⟨E, h⟩ n
  rw [← index_iff_power (Fact.out : p.Prime).one_lt,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro hn
    exact Classical.byContradiction fun missing => hn (values.2 missing)
  · intro inside
    rw [values.1 inside]
    exact one_ne_zero

end Prime

#print axioms integral_correction_iff
#print axioms prime_pow_eq_subst
#print axioms integral_pow_coeff
#print axioms prime_equation_iff_residues
#print axioms prime_equation_iff_lift
#print axioms prime_nondivisibility_iff_power

end GeneralizedParity
