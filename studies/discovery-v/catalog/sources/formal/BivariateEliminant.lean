import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-! An explicit one-variable polynomial certificate for a bivariate multiplier
evaluated on a pointed implicit series. -/

namespace GovernedDiscovery.BivariateRigidity

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Evaluation of the finite coefficient rows F_i(Y) at (X,T). -/
noncomputable def rowValue (rows : ℕ → Polynomial R) (D : ℕ) (T : PowerSeries R) :
    PowerSeries R :=
  ∑ i ∈ Finset.range (D+1), X^i * (rows i).eval₂ C T

/-- The one-variable candidate certificate, directly from the finite coefficient rows. -/
noncomputable def rowEliminant (rows : ℕ → Polynomial R) (G : Polynomial R) (D : ℕ) :
    Polynomial R :=
  (∑ i ∈ Finset.range (D+1), Polynomial.X^i * rows i * G^(D-i)) - G^(D+1)

/-- Clearing the denominators on an implicit series requires no inverses. -/
theorem row_eliminant_eval (rows : ℕ → Polynomial R) (G : Polynomial R) (D : ℕ)
    (T : PowerSeries R) (hT : T = X * G.eval₂ C T) :
    (G.eval₂ C T)^D * (rowValue rows D T - G.eval₂ C T) =
      (rowEliminant rows G D).eval₂ C T := by
  simp only [rowEliminant, rowValue, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_sub,
    Finset.mul_sum, pow_succ _ D]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have bound : i ≤ D := by simpa using Finset.mem_range.mp hi
  have power : T^i = X^i * (G.eval₂ C T)^i := (congrArg (·^i) hT).trans (mul_pow ..)
  have split : (G.eval₂ C T)^D = (G.eval₂ C T)^i * (G.eval₂ C T)^(D-i) := by
    rw [← pow_add, show i+(D-i)=D by omega]
  rw [power, split]
  ring

/-- Row evaluation is congruent modulo the difference of the substituted Y values. -/
theorem row_difference_dvd (rows : ℕ → Polynomial R) (D : ℕ) (U T : PowerSeries R) :
    U-T ∣ rowValue rows D U - rowValue rows D T := by
  simp only [rowValue, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub]
  apply dvd_mul_of_dvd_right
  simpa only [Polynomial.eval_map] using Polynomial.sub_dvd_eval_sub U T ((rows i).map C)

/-- The row representation agrees with evaluation of an actual outer polynomial. -/
theorem eval_eq_rowValue (F : Polynomial (Polynomial R)) (D : ℕ) (T : PowerSeries R)
    (hD : F.natDegree ≤ D) :
    F.eval₂ (Polynomial.eval₂RingHom C T) X = rowValue F.coeff D T := by
  rw [Polynomial.eval₂_eq_sum_range' (Polynomial.eval₂RingHom C T) (by omega : F.natDegree < D+1) X]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- For F(x,Y) = Σ x^i F_i(Y), use its polynomial coefficients as the input rows. -/
noncomputable def eliminant (F : Polynomial (Polynomial R)) (G : Polynomial R) (D : ℕ) :
    Polynomial R := rowEliminant F.coeff G D

/-- The certificate identity specialized to genuine bivariate polynomials. -/
theorem eliminant_eval (F : Polynomial (Polynomial R)) (G : Polynomial R) (D : ℕ)
    (T : PowerSeries R) (hD : F.natDegree ≤ D) (hT : T = X * G.eval₂ C T) :
    (G.eval₂ C T)^D *
        (F.eval₂ (Polynomial.eval₂RingHom C T) X - G.eval₂ C T) =
      (eliminant F G D).eval₂ C T := by
  rw [eval_eq_rowValue F D T hD]
  exact row_eliminant_eval F.coeff G D T hT

/-- At two series, the evaluation difference is divisible by the difference of
the substituted Y values, even for bivariate F with independent x powers. -/
theorem bivariate_difference_dvd (F : Polynomial (Polynomial R)) (U T : PowerSeries R) :
    U-T ∣ F.eval₂ (Polynomial.eval₂RingHom C U) X -
      F.eval₂ (Polynomial.eval₂RingHom C T) X := by
  rw [eval_eq_rowValue F _ U le_rfl, eval_eq_rowValue F _ T le_rfl]
  exact row_difference_dvd F.coeff F.natDegree U T

#print axioms row_eliminant_eval
#print axioms row_difference_dvd
#print axioms eliminant_eval
#print axioms bivariate_difference_dvd

end GovernedDiscovery.BivariateRigidity
