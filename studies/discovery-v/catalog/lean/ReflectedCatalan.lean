import ReflectedSource
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand

namespace GovernedDiscovery.ReflectedSource
open PowerSeries GovernedDiscovery.PolynomialRigidity
open GovernedDiscovery.PolynomialMapCertificate

noncomputable def catalanOver (R : Type*) [CommRing R] : PowerSeries R :=
  map (Nat.castRingHom R) catalanSeries

theorem catalanOver_equation (R : Type*) [CommRing R] :
    catalanOver R = 1 + X*(catalanOver R)^2 := by
  have h := congrArg (map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
  simpa [catalanOver, map_X, mul_comm, add_comm] using h.symm

theorem catalanOver_coeff (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (catalanOver R) = catalan n := by
  simp [catalanOver,coeff_map]

theorem ordinary_unique {R : Type*} [CommRing R] (B : PowerSeries R)
    (hB : B = 1 + X*B^2) : B = catalanOver R := by
  have e (T : PowerSeries R) (ht : T = 1 + X*T^2) :
      T-1 = solution (Polynomial.X^2 + Polynomial.C (2:R)*Polynomial.X + 1) := by
    apply solution_unique
    simp [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,map_ofNat]
    linear_combination ht
  have h := (e B hB).trans (e _ (catalanOver_equation R)).symm
  exact sub_left_injective h

theorem shifted_coeff {R : Type*} [CommRing R] (B : PowerSeries R)
    (hb : B-1 = solution (ofList ([1,0,1] : List R))) (n : ℕ) :
    coeff (n+1) B = if 2 ∣ n then (catalan (n/2) : R) else 0 := by
  let E := expand 2 (by decide) (catalanOver R)
  have he : E = 1 + X^2*E^2 := by
    have h := congrArg (expand 2 (by decide)) (catalanOver_equation R)
    simpa [E,map_add,map_mul,map_pow,expand_X] using h
  have htarget : X*E = solution (ofList ([1,0,1] : List R)) := by
    apply solution_unique
    simp [ofList,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X]
    linear_combination X*he
  have h := congrArg (coeff (n+1)) (hb.trans htarget.symm)
  simpa [coeff_one,coeff_succ_X_mul,E,coeff_expand,catalanOver_coeff] using h

theorem a368633_catalan (A : PowerSeries ℤ)
    (hA : A = 1 + 2*X*A^2-X*(rescale (-1 : ℤ) A)^2) (n : ℕ) :
    ((coeff n A : ℤ) : ZMod 4) = catalan n := by
  have h := congrArg (coeff n) (ordinary_unique _ (a368633_mod_four A hA))
  simpa [coeff_map,catalanOver_coeff] using h

theorem a368633_shifted_catalan (A : PowerSeries ℤ)
    (hA : A = 1 + 2*X*A^2-X*(rescale (-1 : ℤ) A)^2) (n : ℕ) :
    ((coeff (n+1) A : ℤ) : ZMod 6) = if 2 ∣ n then (catalan (n/2) : ZMod 6) else 0 := by
  simpa [coeff_map] using shifted_coeff _ (a368633_mod_six A hA) n

theorem a368634_shifted_catalan (A : PowerSeries ℤ)
    (hA : 2*(A-1) = X*(3*A^2-(rescale (-1 : ℤ) A)^2)) (n : ℕ) :
    ((coeff (n+1) A : ℤ) : ZMod 4) = if 2 ∣ n then (catalan (n/2) : ZMod 4) else 0 := by
  simpa [coeff_map] using shifted_coeff _ (a368634_mod_four A hA) n

theorem a369083_shifted_catalan (A : PowerSeries ℤ)
    (hA : 4*(A-1) = X*(5*A^2-(rescale (-1 : ℤ) A)^2)) (n : ℕ) :
    ((coeff (n+1) A : ℤ) : ZMod 3) = if 2 ∣ n then (catalan (n/2) : ZMod 3) else 0 := by
  simpa [coeff_map] using shifted_coeff _ (a369083_mod_three A hA) n

#print axioms a368633_catalan
#print axioms a368633_shifted_catalan
#print axioms a368634_shifted_catalan
#print axioms a369083_shifted_catalan
end GovernedDiscovery.ReflectedSource
