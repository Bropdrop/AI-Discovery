import FrobeniusOverRing
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Recognizing polynomials in Y^d after substitution of a series supported in 1 modulo d. -/

namespace GovernedDiscovery.LacunaryComposition
open PowerSeries

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If S=X*V(X^d) has order one, an evaluation H(S) supported on multiples of d
forces all coefficients of H at exponents not divisible by d to vanish. -/
theorem polynomial_residues (d : ℕ) (hd : 0<d) (V S : PowerSeries R)
    (hs : S=X*expand d hd.ne' V) (hv : constantCoeff V ≠ 0)
    (H : Polynomial R) (sparse : ∀ n, ¬d∣n → coeff n (H.eval₂ C S)=0) :
    ∀ n, ¬d∣n → H.coeff n=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let I := Finset.range (max n H.natDegree + 1)
    have expr : H.eval₂ C S = ∑ j ∈ I, C (H.coeff j)*S^j :=
      Polynomial.eval₂_eq_sum_range' C (by omega : H.natDegree<max n H.natDegree+1) S
    have coeff_term (j : ℕ) : coeff n (C (H.coeff j)*S^j) =
        H.coeff j * (if j≤n then coeff (n-j) (expand d hd.ne' (V^j)) else 0) := by
      rw [coeff_C_mul,hs,mul_pow,← map_pow,coeff_X_pow_mul']
    have uniq : coeff n (H.eval₂ C S) = H.coeff n * constantCoeff V ^ n := by
      rw [expr,map_sum,Finset.sum_eq_single n]
      · rw [coeff_term,if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
            constantCoeff_expand,map_pow]
      · intro j _ hj
        rw [coeff_term]
        by_cases le : j≤n
        · rw [if_pos le]
          by_cases dv : d∣j
          · have off : ¬d∣n-j := fun h => hn (by simpa [Nat.add_sub_of_le le] using dvd_add dv h)
            rw [coeff_expand_of_not_dvd _ _ _ off,mul_zero]
          · rw [ih j (lt_of_le_of_ne le hj) dv,zero_mul]
        · rw [if_neg le,mul_zero]
      · intro no
        exact (no (Finset.mem_range.mpr (by omega : n<max n H.natDegree+1))).elim
    exact (mul_eq_zero.mp (uniq.symm.trans (sparse n hn))).resolve_right (pow_ne_zero _ hv)

omit [IsDomain R] in
/-- The ordinary polynomial contract removes a common exponent factor d. -/
theorem polynomial_expand_contract (d : ℕ) (hd : 0<d) (H : Polynomial R)
    (h : ∀ n, ¬d∣n → H.coeff n=0) :
    Polynomial.expand R d (Polynomial.contract d H) = H := by
  ext n
  rw [Polynomial.coeff_expand hd]
  by_cases dv : d∣n
  · rw [if_pos dv,Polynomial.coeff_contract hd.ne',Nat.div_mul_cancel dv]
  · rw [if_neg dv,h n dv]

/-- On the prime field, even the iterated coefficient Frobenius is the identity. -/
theorem field_power_expand (p r : ℕ) [Fact p.Prime] (B : PowerSeries (ZMod p)) :
    B^(p^r) = expand (p^r) (pow_ne_zero r (Fact.out : p.Prime).ne_zero) B := by
  rw [GeneralizedParity.primePower_eq_map_expand]
  have id : iterateFrobenius (ZMod p) p r = RingHom.id _ := Subsingleton.elim _ _
  rw [id,PowerSeries.map_id]; rfl

theorem eval_expand (p r : ℕ) [Fact p.Prime] (S : PowerSeries (ZMod p)) (G : Polynomial (ZMod p)) :
    (Polynomial.expand (ZMod p) (p^r) G).eval₂ C S =
      expand (p^r) (pow_ne_zero r (Fact.out : p.Prime).ne_zero) (G.eval₂ C S) := by
  change (G.comp (Polynomial.X^(p^r))).eval₂ C S = _
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, field_power_expand]
  let w := expand (R := ZMod p) (p^r) (pow_ne_zero r (Fact.out : p.Prime).ne_zero)
  have hc : (w : PowerSeries (ZMod p) →+* PowerSeries (ZMod p)).comp C = C :=
    RingHom.ext fun z => expand_C _ (pow_ne_zero r (Fact.out : p.Prime).ne_zero) z
  change _ = (w : PowerSeries (ZMod p) →+* PowerSeries (ZMod p)) (G.eval₂ C S)
  rw [Polynomial.hom_eval₂,hc]; rfl

#print axioms polynomial_residues
#print axioms polynomial_expand_contract
#print axioms eval_expand

end GovernedDiscovery.LacunaryComposition
