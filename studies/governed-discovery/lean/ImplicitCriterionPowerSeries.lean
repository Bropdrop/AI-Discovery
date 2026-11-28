import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.RingTheory.PowerSeries.Basic
import ImplicitCriterionWitness
import ImplicitCriterionIdeal

/-!
# The finite numerator test in the usual ring of formal power series

Specialize the division-free coefficient algorithm to any commutative coefficient
ring. Taking R = ZMod p gives the desired finite-field criterion for prime p.
-/

namespace GeneralizedParity.ImplicitCriterion

noncomputable def seriesMaps (R : Type*) [CommRing R] : CoefficientMaps R (PowerSeries R) where
  embed := PowerSeries.C
  aug := PowerSeries.constantCoeff
  embed_zero := map_zero _
  embed_add := map_add _
  aug_zero := map_zero _
  aug_add := map_add _
  aug_mul := map_mul _
  aug_embed := PowerSeries.constantCoeff_C

/-- For the pointed series S in the ordinary power-series ring, every polynomial
relation is recognized by a finite zero test in the coefficient ring. -/
theorem powerSeries_zero_iff {R : Type*} [CommRing R] (p d : ℕ) (hp : 0 < p)
    (S : PowerSeries R) (hS : S = 1 + PowerSeries.X * S^p) (row : ℕ → List R) :
    evalRows PowerSeries.C PowerSeries.X S d row = 0 ↔ ∀ c ∈ numerator p d row, c=0 := by
  apply zero_iff_numerator (seriesMaps R) p d PowerSeries.X S hp hS
  · change PowerSeries.constantCoeff (S-1) = 0
    have constant : PowerSeries.constantCoeff S = 1 := by
      simpa using congrArg (PowerSeries.constantCoeff (R := R)) hS
    simp [constant]
  · intro u hu
    apply PowerSeries.X_mul_injective
    simpa using hu

/-- The first nonzero coefficient of the translated numerator gives exactly the degree
and value of the first nonzero coefficient of the residual P(X,S). -/
theorem powerSeries_witness {R : Type*} [CommRing R] (q d r : ℕ) (c : R)
    (S : PowerSeries R) (hS : S = 1 + PowerSeries.X * S^(q+1)) (row : ℕ → List R)
    (tail : List R) (digits : numerator (q+1) d row = List.replicate r 0 ++ c::tail) :
    (∀ i < r, PowerSeries.coeff i (evalRows PowerSeries.C PowerSeries.X S d row) = 0) ∧
      PowerSeries.coeff r (evalRows PowerSeries.C PowerSeries.X S d row) = c := by
  obtain ⟨u, hu, hc⟩ := locate_coefficient (seriesMaps R) q d r c PowerSeries.X S
    (PowerSeries.constantCoeff_one) (PowerSeries.constantCoeff_X) hS row tail digits
  change evalRows PowerSeries.C PowerSeries.X S d row = _ at hu
  change PowerSeries.constantCoeff u = c at hc
  rw [hu]
  constructor
  · intro i hi
    rw [PowerSeries.coeff_X_pow_mul', if_neg (Nat.not_le_of_gt hi)]
  · simpa [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc

/-- The principal-ideal description of every polynomial relation of the fixed point. -/
theorem powerSeries_zero_iff_dvd {R : Type*} [CommRing R] (q d : ℕ)
    (S : PowerSeries R) (hS : S = 1 + PowerSeries.X*S^(q+1)) (row : ℕ → List R) :
    evalRows PowerSeries.C PowerSeries.X S d row = 0 ↔
      implicitPolynomial R (q+1) ∣ bivariatePolynomial d row := by
  constructor
  · intro h
    exact dvd_of_zero_numerator q d row ((powerSeries_zero_iff (q+1) d (by omega) S hS row).mp h)
  · exact eval_zero_of_dvd q d PowerSeries.C PowerSeries.X S hS row

#print axioms powerSeries_zero_iff_dvd
#print axioms powerSeries_witness
#print axioms powerSeries_zero_iff

end GeneralizedParity.ImplicitCriterion
