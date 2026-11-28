import A186997Ballot
import A186997Resolution

namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

private theorem catalan_power_at_five : coeff 5 (H^2)=132 := by
  have h:=catalan_power_ballot 2 5
  norm_num [Nat.choose] at h
  omega

private theorem catalan_power_at_three : coeff 3 (H^4)=48 := by
  have h:=catalan_power_ballot 4 3
  norm_num [Nat.choose] at h
  omega

/-- The small coefficients responsible for the exceptional residual orders. -/
theorem source_initial_signed (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4) :
    coeff 1 A=1 ∧ coeff 2 A=4 ∧ coeff 6 A=3816 := by
  rw [series_unique A source]
  have h1:=coeff_decomposition 2
  have h2:=coeff_decomposition 3
  have h6:=coeff_decomposition 7
  have u2:=coeff_u 2 (by decide)
  have u3:=coeff_u 3 (by decide)
  have u7:=coeff_u 7 (by decide)
  have t20:=coeff_u_pow 2 0
  have t21:=coeff_u_pow 2 1
  have t25:=coeff_u_pow 2 5
  have t43:=coeff_u_pow 4 3
  have t61:=coeff_u_pow 6 1
  norm_num [H_pow_coeff_zero,H_pow_coeff_one,catalan_power_at_five,catalan_power_at_three]
    at t20 t21 t25 t43 t61
  norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose] at u2 u3 u7
  rw [show Finset.Icc 1 (2/2:ℕ)={1} by decide,Finset.sum_singleton] at h1
  rw [show Finset.Icc 1 (3/2:ℕ)={1} by decide,Finset.sum_singleton] at h2
  rw [show Finset.Icc 1 (7/2:ℕ)={1,2,3} by decide] at h6
  norm_num [t20,t21,t25,t43,t61,u2,u3,u7,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
    at h1 h2 h6
  exact ⟨by simpa only [show (2:ℕ)=1+1 by rfl,coeff_succ_X_mul] using h1,
    by simpa only [show (3:ℕ)=2+1 by rfl,coeff_succ_X_mul] using h2,
    by simpa only [show (7:ℕ)=6+1 by rfl,coeff_succ_X_mul] using h6⟩

#print axioms source_initial_signed
end GovernedDiscovery.A186997.Signed
