import Mathlib.RingTheory.PowerSeries.Derivative

namespace GovernedDiscovery.A186997
open PowerSeries

/-- Formal differentiation gives an exact coefficient identity without any
hypothesis on the constant coefficient of H, and with any natural exponent. -/
theorem log_derivative_coeff (H : PowerSeries ℤ) (M j : ℕ) (hj : 0<j) :
    (j:ℤ) * coeff j (H^M) =
      (M:ℤ) * coeff (j-1) (H^(M-1) * PowerSeries.derivative ℤ H) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have h := congrArg (coeff i) (PowerSeries.derivative_pow H M)
  rw [PowerSeries.coeff_derivative,mul_assoc,← map_natCast (PowerSeries.C (R:=ℤ)) M,
    PowerSeries.coeff_C_mul] at h
  simpa [mul_comm] using h

theorem exponent_dvd_weighted_coeff (H : PowerSeries ℤ) (M j : ℕ) (hj : 0<j) :
    (M:ℤ) ∣ (j:ℤ)*coeff j (H^M) :=
  ⟨coeff (j-1) (H^(M-1)*PowerSeries.derivative ℤ H),log_derivative_coeff H M j hj⟩

theorem coeff_zero_pow (H : PowerSeries ℤ) (M : ℕ) :
    coeff 0 (H^M)=(coeff 0 H)^M := by simp [coeff_zero_eq_constantCoeff_apply]

theorem coeff_one_pow (H : PowerSeries ℤ) (M : ℕ) :
    coeff 1 (H^M)=(M:ℤ)*(coeff 0 H)^(M-1)*coeff 1 H := by
  have h:=log_derivative_coeff H M 1 (by decide)
  have hd : constantCoeff (PowerSeries.derivative ℤ H)=coeff 1 H := by
    rw [← coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_derivative]
    simp
  simpa [coeff_zero_eq_constantCoeff_apply,hd,mul_assoc] using h

theorem initial_coefficients (H : PowerSeries ℤ) (M : ℕ)
    (h0 : coeff 0 H=1) (h1 : coeff 1 H=1) :
    coeff 0 (H^M)=1 ∧ coeff 1 (H^M)=(M:ℤ) := by
  simp [coeff_zero_pow,coeff_one_pow,h0,h1]

#print axioms log_derivative_coeff
#print axioms exponent_dvd_weighted_coeff
#print axioms coeff_one_pow
#print axioms initial_coefficients
end GovernedDiscovery.A186997
