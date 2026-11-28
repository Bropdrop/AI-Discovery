import PolynomialRigidity
import FrobeniusOverRing

/-!
# Which polynomial equations produce the exact repunit coefficients?

Combining triangular rigidity with the Frobenius classification distinguishes
equality of coefficient values from equality of the support. The integral
version reduces both the source equation and its polynomial coefficientwise.
-/

namespace GovernedDiscovery.PolynomialRigidity
open PowerSeries
open GeneralizedParity (repunitIndex)

variable {R : Type*} [CommRing R]

theorem map_fixed_at_one {D : Type*} [CommRing D] (f : R →+* D) (P : Polynomial R)
    (A : PowerSeries R) (hA : A = 1 + X*P.eval₂ C A) :
    map f A = 1 + X*(P.map f).eval₂ C (map f A) := by
  have h := congrArg (map f) hA
  rw [map_add,map_one,map_mul,map_X,Polynomial.hom_eval₂] at h
  rw [Polynomial.eval₂_map]
  have hc : (map f).comp C = C.comp f := RingHom.ext fun t => map_C f t
  rw [hc] at h
  exact h

/-- The exact 0/1 coefficient pattern characterizes the polynomial as a
formal polynomial, even over a finite ring where many polynomial functions coincide. -/
theorem exact_repunit_iff_monomial (p r : ℕ) [Fact p.Prime] [CharP R p]
    (P : Polynomial R) (A : PowerSeries R) (hA : A = 1 + X*P.eval₂ C A) :
    (∀ n : ℕ, ((∃ k, n = repunitIndex (p^r) k) → coeff n A = 1) ∧
      ((¬ ∃ k, n = repunitIndex (p^r) k) → coeff n A = 0)) ↔ P = Polynomial.X^(p^r) := by
  rw [← GeneralizedParity.ring_equation_iff_residues p r]
  constructor
  · intro eq
    have hm : A = 1 + X*(Polynomial.X^(p^r) : Polynomial R).eval₂ C A := by
      simpa only [Polynomial.eval₂_X_pow] using eq
    exact (rigidity_at_one hA hm (by simp)).mp rfl
  · intro hp
    simpa only [hp,Polynomial.eval₂_X_pow] using hA

/-- Integer polynomial entries can be checked by reducing their multipliers
modulo the prime, with no restriction on their degrees. -/
theorem integral_exact_repunit_iff (p r : ℕ) [Fact p.Prime]
    (P : Polynomial ℤ) (A : PowerSeries ℤ) (hA : A = 1 + X*P.eval₂ C A) :
    (∀ n : ℕ, ((∃ k, n = repunitIndex (p^r) k) → ((coeff n A : ℤ) : ZMod p) = 1) ∧
      ((¬ ∃ k, n = repunitIndex (p^r) k) → ((coeff n A : ℤ) : ZMod p) = 0)) ↔
    P.map (Int.castRingHom (ZMod p)) = Polynomial.X^(p^r) := by
  let f := Int.castRingHom (ZMod p)
  simpa only [f,coeff_map,Int.coe_castRingHom] using
    exact_repunit_iff_monomial p r (P.map f) (map f A) (map_fixed_at_one f P A hA)

#print axioms map_fixed_at_one
#print axioms exact_repunit_iff_monomial
#print axioms integral_exact_repunit_iff
end GovernedDiscovery.PolynomialRigidity
