import PolynomialRigidity

/-!
# A finite support gap forces a binomial implicit multiplier

At degree bound d the absence of coefficients in positions 2 through d
forces every intermediate term of the multiplier to vanish. No characteristic
or assumption that the leading coefficient is invertible is needed.
-/

namespace GovernedDiscovery.PolynomialRigidity
open PowerSeries
variable {R : Type*} [CommRing R] {S : PowerSeries R} {P : Polynomial R}

theorem degree_bounded_iff_gap (hS : S = X*P.eval₂ C S) (hP0 : P.coeff 0=1)
    (d : ℕ) (hd : 1 < d) (hdeg : P.natDegree ≤ d) :
    (∀ i, 1 < i → i ≤ d → coeff i S = 0) ↔
      P = 1 + Polynomial.C (P.coeff d)*Polynomial.X^d := by
  have hx : (X : PowerSeries R) = X*(1 : Polynomial R).eval₂ C X := by simp
  have initial := (first_discrepancy hS hx (by simp) 1 (by
    intro i hi
    have : i=0 := by omega
    simpa [this] using hP0)).1
  have htest := prefix_iff hS hx (by simp) d
  constructor
  · intro gap
    have pc := htest.mp (fun i hi => by
      by_cases h : i ≤ 1
      · exact initial i h
      · rw [gap i (by omega) hi, coeff_X, if_neg (by omega)])
    ext i
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    by_cases hil : i < d
    · simp [pc i hil, ne_of_lt hil]
    · by_cases eq : i = d
      · subst i
        simp [Polynomial.coeff_one, Nat.ne_of_gt (by omega : 0 < d)]
      · have hdi : d < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hdi)]
        simp [Polynomial.coeff_one, eq, Nat.ne_of_gt (by omega : 0 < i)
        ]
  · intro shape
    have pc (i : ℕ) (hi : i < d) : P.coeff i = (1 : Polynomial R).coeff i := by
      have h := congrArg (fun B : Polynomial R => B.coeff i) shape
      simpa [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow, ne_of_lt hi, ne_of_gt hi] using h
    intro i hi hid
    rw [htest.mpr pc i hid, coeff_X, if_neg (by omega)]

#print axioms degree_bounded_iff_gap
end GovernedDiscovery.PolynomialRigidity
