import BivariateEliminant
import ClearedDiscrepancy

/-! Finite certificates for bivariate implicit equations, with both the finite
row API for computed certificates and the ordinary polynomial API. -/

namespace GovernedDiscovery.BivariateRigidity
open PowerSeries
variable {R : Type*} [CommRing R] {U T : PowerSeries R} {G : Polynomial R}

theorem row_first_discrepancy (rows : ℕ → Polynomial R) (D : ℕ)
    (hU : U = X*rowValue rows D U) (hT : T = X*G.eval₂ C T) (hOne : G.coeff 0=1)
    (j : ℕ) (hsmall : ∀ i < j, (rowEliminant rows G D).coeff i = 0) :
    (∀ i ≤ j, coeff i U = coeff i T) ∧
    coeff (j+1) U - coeff (j+1) T = (rowEliminant rows G D).coeff j :=
  cleared_first_discrepancy (F := rowValue rows D) hU hT hOne
    (row_difference_dvd rows D U T) (row_eliminant_eval rows G D T hT) j hsmall

theorem row_equal_iff (rows : ℕ → Polynomial R) (D : ℕ)
    (hU : U = X*rowValue rows D U) (hT : T = X*G.eval₂ C T) (hOne : G.coeff 0=1) :
    U = T ↔ rowEliminant rows G D = 0 :=
  cleared_equal_iff (F := rowValue rows D) hU hT hOne
    (row_difference_dvd rows D U T) (row_eliminant_eval rows G D T hT)

/-- A generated certificate can present the equality of two polynomial sums
directly, with no subtraction and no auxiliary numerator. -/
theorem bivariate_equal (rows : ℕ → Polynomial R) (D : ℕ)
    (hU : U = X * ∑ i ∈ Finset.range (D+1), X^i*(rows i).eval₂ C U)
    (hT : T = X*G.eval₂ C T) (hOne : G.coeff 0=1)
    (hN : (∑ i ∈ Finset.range (D+1), Polynomial.X^i*rows i*G^(D-i)) = G^(D+1)) :
    U = T :=
  (row_equal_iff rows D hU hT hOne).mpr (sub_eq_zero.mpr hN)

theorem polynomial_first_discrepancy (F : Polynomial (Polynomial R)) (D : ℕ)
    (hD : F.natDegree ≤ D) (hU : U = X*F.eval₂ (Polynomial.eval₂RingHom C U) X)
    (hT : T = X*G.eval₂ C T) (hOne : G.coeff 0=1)
    (j : ℕ) (hsmall : ∀ i < j, (eliminant F G D).coeff i = 0) :
    (∀ i ≤ j, coeff i U = coeff i T) ∧
    coeff (j+1) U - coeff (j+1) T = (eliminant F G D).coeff j :=
  cleared_first_discrepancy (F := fun Y => F.eval₂ (Polynomial.eval₂RingHom C Y) X)
    hU hT hOne (bivariate_difference_dvd F U T) (eliminant_eval F G D T hD hT) j hsmall

theorem polynomial_equal_iff (F : Polynomial (Polynomial R)) (D : ℕ)
    (hD : F.natDegree ≤ D) (hU : U = X*F.eval₂ (Polynomial.eval₂RingHom C U) X)
    (hT : T = X*G.eval₂ C T) (hOne : G.coeff 0=1) :
    U = T ↔ eliminant F G D = 0 :=
  cleared_equal_iff (F := fun Y => F.eval₂ (Polynomial.eval₂RingHom C Y) X)
    hU hT hOne (bivariate_difference_dvd F U T) (eliminant_eval F G D T hD hT)

#print axioms row_first_discrepancy
#print axioms bivariate_equal
#print axioms polynomial_first_discrepancy
#print axioms polynomial_equal_iff
end GovernedDiscovery.BivariateRigidity
