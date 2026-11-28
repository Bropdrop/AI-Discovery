import PolynomialMapCertificate
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace GovernedDiscovery.A363560
open PowerSeries GovernedDiscovery.PolynomialRigidity
open GovernedDiscovery.PolynomialMapCertificate

/-- Cancellation takes place in the integral series ring, before reduction modulo three. -/
theorem integral_shift (A : PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (hA : A^3 = 1 + X*(A + A^2 + A^9)) :
    A-1 = X*(1+(A-1)^7+3*((A-1)+3*(A-1)^2+6*(A-1)^3+
      7*(A-1)^4+5*(A-1)^5+2*(A-1)^6)) := by
  have hn : A^2+A+1 ≠ 0 := by
    intro h
    have hh := congrArg (constantCoeff (R := ℤ)) h
    simp [h0] at hh
  apply mul_right_cancel₀ hn
  linear_combination hA

/-- The printed cubic defines a unique integral series on its constant-one branch. -/
theorem cubic_exists_unique : ∃! A : PowerSeries ℤ, constantCoeff A = 1 ∧
    A^3 = 1 + X*(A+A^2+A^9) := by
  let P : Polynomial ℤ := Polynomial.X - Polynomial.X^3 + Polynomial.X^4 -
    Polynomial.X^6 + Polynomial.X^7
  obtain ⟨A, hA, hu⟩ := existsUnique_at_one P
  have hval (B : PowerSeries ℤ) :
      P.eval₂ C B = B-B^3+B^4-B^6+B^7 := by
    simp [P,Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X]
  rw [hval] at hA
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · have h := congrArg (constantCoeff (R := ℤ)) hA
    simpa using h
  · linear_combination (A^2+A+1)*hA
  · intro B hB
    apply hu
    rw [hval]
    linear_combination integral_shift B hB.1 hB.2

theorem septic_exists_unique : ∃! C₇ : PowerSeries (ZMod 3), C₇ = 1+X*C₇^7 := by
  have hv (B : PowerSeries (ZMod 3)) :
      (Polynomial.X^7 : Polynomial (ZMod 3)).eval₂ C B = B^7 := by
    rw [Polynomial.eval₂_pow,Polynomial.eval₂_X]
  obtain ⟨D, hd, hu⟩ := existsUnique_at_one (Polynomial.X^7 : Polynomial (ZMod 3))
  refine ⟨D, ?_, ?_⟩
  · change D = 1 + X*(Polynomial.X^7 : Polynomial (ZMod 3)).eval₂ C D at hd
    rwa [hv] at hd
  · intro B hB
    apply hu
    change B = 1 + X*(Polynomial.X^7 : Polynomial (ZMod 3)).eval₂ C B
    rwa [hv]

/-- Translate the original cubic to its integer coefficient list, then reduce the list. -/
theorem original_to_integral_list (A : PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (hA : A^3 = 1 + X*(A+A^2+A^9)) :
    map (Int.castRingHom (ZMod 3)) A - 1 =
      solution (ofList ([1,3,9,18,21,15,6,1] : List (ZMod 3))) := by
  let f := Int.castRingHom (ZMod 3)
  have hp : A-1 = X*(ofList ([1,3,9,18,21,15,6,1] : List ℤ)).eval₂ C (A-1) := by
    simp [ofList, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X]
    linear_combination integral_shift A h0 hA
  apply solution_unique
  have h := congrArg (map f) hp
  simp only [map_sub, map_one, map_mul, map_X, Polynomial.hom_eval₂] at h
  have hf : (map f).comp C = C.comp f := RingHom.ext fun t => map_C f t
  rw [hf] at h
  have hm (a : List ℤ) : (ofList a).map f = ofList (a.map f) := by
    induction a with
    | nil => simp [ofList]
    | cons c t ih => simp [ofList, ih]
  rw [← Polynomial.eval₂_map, hm] at h
  have hv : [1,3,9,18,21,15,6,1].map f = ([1,3,9,18,21,15,6,1] : List (ZMod 3)) := by decide
  rw [hv] at h
  exact h

theorem original_to_canonical (A : PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (hA : A^3 = 1 + X*(A+A^2+A^9)) :
    map (Int.castRingHom (ZMod 3)) A - 1 =
      solution (ofList ([1,0,0,0,0,0,0,1] : List (ZMod 3))) := by
  have hw : ([1,3,9,18,21,15,6,1] : List (ZMod 3)) = [1,0,0,0,0,0,0,1] := by decide
  rw [← hw]
  exact original_to_integral_list A h0 hA

/-- The ternary reduction on every coefficient is read from a septenary
Fuss–Catalan solution without comparing a finite coefficient table. -/
theorem full_residues (A : PowerSeries ℤ) (h0 : constantCoeff A = 1)
    (hA : A^3 = 1 + X*(A+A^2+A^9))
    (C₇ : PowerSeries (ZMod 3)) (hc : C₇ = 1 + X*C₇^7) (n : ℕ) :
    ((coeff (n+1) A : ℤ) : ZMod 3) = if 7 ∣ n then coeff (n/7) C₇ else 0 := by
  let E := expand 7 (by decide) C₇
  have he : E = 1 + X^7 * E^7 := by
    have h := congrArg (expand 7 (by decide)) hc
    simpa [E, map_add, map_mul, map_pow, expand_X] using h
  have htarget : X*E = solution (ofList ([1,0,0,0,0,0,0,1] : List (ZMod 3))) := by
    apply solution_unique
    simp [ofList, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X]
    linear_combination X*he
  have h := congrArg (coeff (n+1)) ((original_to_canonical A h0 hA).trans htarget.symm)
  simpa [coeff_map, coeff_one, coeff_succ_X_mul,E,coeff_expand] using h

#print axioms cubic_exists_unique
#print axioms septic_exists_unique
#print axioms original_to_canonical
#print axioms full_residues
end GovernedDiscovery.A363560
