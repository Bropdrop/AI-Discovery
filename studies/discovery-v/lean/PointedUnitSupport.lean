import UnitConstantNormalization
import WeightedSubstitution

/-! Complete bounded-degree support classification for pointed equations of arbitrary unit slope. -/

namespace GovernedDiscovery.UnitConstantNormalization

open PowerSeries GeneralizedParity

variable {R : Type*} [CommSemiring R]

/-- The pointed convention has zero series constant and linear coefficient c=P(0). -/
theorem pointed_fixed_iff (c : Rˣ) (P : Polynomial R) (S : PowerSeries R) :
    (S = X * P.eval₂ C S) ↔
    C (↑c⁻¹ : R) * S = X * (normalized c P).eval₂ C (C (↑c⁻¹ : R) * S) := by
  have recover : C (↑c : R) * (C (↑c⁻¹ : R) * S) = S := by
    rw [← mul_assoc, ← map_mul]; simp
  rw [normalized_eval, recover]
  calc
    _ ↔ C (↑c⁻¹ : R) * S = C (↑c⁻¹ : R) * (X * P.eval₂ C S) :=
      (c⁻¹.isUnit.map C).mul_right_inj.symm
    _ ↔ _ := by rw [mul_left_comm (C (↑c⁻¹ : R)) X]

theorem normalized_binomial (c : Rˣ) (a : R) (j : ℕ) :
    normalized c (Polynomial.C (↑c : R) + Polynomial.C a * Polynomial.X^(j+1)) =
      1 + Polynomial.C (a*(c : R)^j) * Polynomial.X^(j+1) := by
  ext n
  cases n with
  | zero =>
    simp [normalized_coeff, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  | succ n =>
    simp only [normalized_coeff_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_one, Nat.succ_ne_zero,
      if_false, zero_add]
    by_cases h : n=j
    · subst n; simp
    · simp [h]

theorem normalized_binomial_iff (c : Rˣ) (P : Polynomial R) (a : R) (j : ℕ) :
    normalized c P = 1 + Polynomial.C (a*(c : R)^j) * Polynomial.X^(j+1) ↔
    P = Polynomial.C (↑c : R) + Polynomial.C a * Polynomial.X^(j+1) := by
  rw [← normalized_binomial]
  constructor
  · intro h
    simpa only [normalized_inverse] using congrArg (normalized c⁻¹) h
  · exact congrArg (normalized c)

/-- A pointed driver of degree at most d has full positive repunit support exactly when
it is binomial and its rescaled top coefficient meets the prime, cofactor and arity test. -/
theorem unit_bounded_polynomial_support_iff {m d t : ℕ} (hm : 1<m) (hd : 1<d)
    (c : (ZMod m)ˣ) (P : Polynomial (ZMod m)) (S : PowerSeries (ZMod m))
    (hS : S = X*P.eval₂ C S) (h0 : P.coeff 0 = (c : ZMod m)) (hdeg : P.natDegree ≤ d)
    (ht : (t : ZMod m) = P.coeff d * (c : ZMod m)^(d-1)) :
    (∀ n, coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex d (k+1)) ↔
      P=Polynomial.C (↑c : ZMod m)+Polynomial.C (P.coeff d)*Polynomial.X^d ∧
      ∃ p u r : ℕ, p.Prime ∧ m=p*u ∧ ¬p∣t ∧ u∣t^2 ∧ d=p^r := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have ht' : (t : ZMod m) = P.coeff (j+1) * (c : ZMod m)^j := by simpa using ht
  have normalized_zero : (normalized c P).coeff 0 = 1 := by rw [normalized_coeff, h0]; simp
  have norm := WeightedRepunit.bounded_polynomial_support_iff hm hd
    ((pointed_fixed_iff c P S).mp hS) normalized_zero
    ((normalized_natDegree c P) ▸ hdeg) (ht'.trans (normalized_coeff_succ c P j).symm)
  simp only [ne_eq, scaled_coeff_zero_iff] at norm
  rw [ht', normalized_binomial_iff] at norm
  exact norm

#print axioms pointed_fixed_iff
#print axioms normalized_binomial_iff
#print axioms unit_bounded_polynomial_support_iff

end GovernedDiscovery.UnitConstantNormalization
