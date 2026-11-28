import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-! Normalization of the constant of a polynomial implicit equation by a unit. -/

namespace GovernedDiscovery.UnitConstantNormalization

open PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The normalized driver is c⁻¹P(cY). -/
noncomputable def normalized (c : Rˣ) (P : Polynomial R) : Polynomial R :=
  Polynomial.C (↑c⁻¹ : R) * P.comp (Polynomial.C (↑c : R) * Polynomial.X)

theorem normalized_coeff (c : Rˣ) (P : Polynomial R) (n : ℕ) :
    (normalized c P).coeff n = (↑c⁻¹ : R) * (P.coeff n * (c : R)^n) := by
  simp [normalized, Polynomial.coeff_C_mul]

/-- Positive-degree terms are scaled by c^(d−1) in degree d. -/
theorem normalized_coeff_succ (c : Rˣ) (P : Polynomial R) (n : ℕ) :
    (normalized c P).coeff (n+1) = P.coeff (n+1) * (c : R)^n := by
  rw [normalized_coeff, pow_succ]
  calc
    _ = (P.coeff (n+1) * (c : R)^n) * ((↑c⁻¹ : R) * c) := by ac_rfl
    _ = _ := by simp

theorem normalized_coeff_zero_iff (c : Rˣ) (P : Polynomial R) (n : ℕ) :
    (normalized c P).coeff n = 0 ↔ P.coeff n = 0 := by
  rw [normalized_coeff]
  change (↑c⁻¹ : R) * (P.coeff n * ((↑(c^n) : R))) = 0 ↔ P.coeff n = 0
  rw [Units.mul_right_eq_zero, Units.mul_left_eq_zero]

theorem normalized_natDegree (c : Rˣ) (P : Polynomial R) :
    (normalized c P).natDegree = P.natDegree := by
  have degree (n : ℕ) : (normalized c P).natDegree ≤ n ↔ P.natDegree ≤ n := by
    simp only [Polynomial.natDegree_le_iff_coeff_eq_zero, normalized_coeff_zero_iff]
  exact le_antisymm ((degree P.natDegree).mpr le_rfl) ((degree _).mp le_rfl)

theorem normalized_eval (c : Rˣ) (P : Polynomial R) (T : PowerSeries R) :
    (normalized c P).eval₂ C T = C (↑c⁻¹ : R) * P.eval₂ C (C (↑c : R) * T) := by
  simp only [normalized, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_comp, Polynomial.eval₂_X]

/-- The two fixed-series equations are equivalent, with no domain assumption. -/
theorem scaled_fixed_iff (c : Rˣ) (P : Polynomial R) (T : PowerSeries R) :
    (C (↑c : R) * T = C (↑c : R) + X * P.eval₂ C (C (↑c : R) * T)) ↔
      T = 1 + X * (normalized c P).eval₂ C T := by
  rw [normalized_eval]
  have cancel : C (↑c : R) * C (↑c⁻¹ : R) = (1 : PowerSeries R) := by
    rw [← map_mul]; simp
  have eq : C (↑c : R) * (1 + X * (C (↑c⁻¹ : R) * P.eval₂ C (C (↑c : R) * T))) =
      C (↑c : R) + X * P.eval₂ C (C (↑c : R) * T) := by
    rw [mul_add, mul_one]
    congr 1
    calc
      _ = (C (↑c : R) * C (↑c⁻¹ : R)) * (X * P.eval₂ C (C (↑c : R) * T)) := by ac_rfl
      _ = _ := by rw [cancel, one_mul]
  rw [← eq]
  exact (c.isUnit.map C).mul_right_inj

/-- Multiplication by c⁻¹ converts any given source series to the normalized problem. -/
theorem fixed_iff (c : Rˣ) (P : Polynomial R) (S : PowerSeries R) :
    (S = C (↑c : R) + X * P.eval₂ C S) ↔
      C (↑c⁻¹ : R) * S = 1 + X * (normalized c P).eval₂ C (C (↑c⁻¹ : R) * S) := by
  have a : C (↑c : R) * (C (↑c⁻¹ : R) * S) = S := by
    rw [← mul_assoc, ← map_mul]; simp
  simpa only [a] using scaled_fixed_iff c P (C (↑c⁻¹ : R) * S)

/-- Unit scaling preserves every coefficient's vanishing and nonvanishing. -/
theorem scaled_coeff_zero_iff (c : Rˣ) (T : PowerSeries R) (n : ℕ) :
    coeff n (C (↑c : R)*T) = 0 ↔ coeff n T = 0 := by
  rw [coeff_C_mul]; simp

theorem scaled_support_iff (c : Rˣ) (T : PowerSeries R) (D : Set ℕ) :
    (∀ n, coeff n (C (↑c : R)*T) ≠ 0 ↔ n ∈ D) ↔
    (∀ n, coeff n T ≠ 0 ↔ n ∈ D) := by
  simp only [ne_eq, scaled_coeff_zero_iff]

/-- The change of unit is reversible as an operation on actual polynomials. -/
theorem normalized_inverse (c : Rˣ) (P : Polynomial R) :
    normalized c⁻¹ (normalized c P) = P := by
  ext n
  rw [normalized_coeff, normalized_coeff]
  calc
    _ = P.coeff n * (((↑(c⁻¹)⁻¹ : R) * (↑c⁻¹ : R)) * (((c : R) * (↑c⁻¹ : R))^n)) := by
      rw [mul_pow]; ac_rfl
    _ = _ := by simp

#print axioms normalized_coeff_succ
#print axioms normalized_natDegree
#print axioms fixed_iff
#print axioms scaled_support_iff
#print axioms normalized_inverse

end GovernedDiscovery.UnitConstantNormalization
