import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring

/-! Binary valuation estimates for the binomial coefficients in the Hanna Lagrange expansion. -/

namespace GovernedDiscovery.Hanna
/-- Number of ones in the binary expansion. -/
def ones (n : Nat) := (Nat.digits 2 n).sum
/-- The 2-adic order of a nonzero natural number, extended by zero at 0
as in natural prime factorization in Mathlib. -/
def v₂ (n : Nat) := n.factorization 2

theorem v_mul (a b : Nat) (ha : a≠0) (hb : b≠0) : v₂ (a*b)=v₂ a+v₂ b := by
  simp [v₂,Nat.factorization_mul ha hb]
theorem v_factorial (n : Nat) : v₂ n.factorial + ones n = n := by
  have h := Nat.sub_one_mul_factorization_factorial (n:=n) Nat.prime_two
  simp only [Nat.reduceSub,Nat.one_mul] at h
  have := Nat.digit_sum_le 2 n
  unfold v₂ ones; omega

theorem choose_add (a b : Nat) :
    v₂ ((a+b).choose b) + ones (a+b)=ones a+ones b := by
  have eq := congrArg v₂ (Nat.add_choose_mul_factorial_mul_factorial a b)
  have hpos : (a+b).choose b ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [v_mul _ _ (Nat.mul_ne_zero hpos (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b),
    v_mul _ _ hpos (Nat.factorial_ne_zero a)] at eq
  have ha := v_factorial a
  have hb := v_factorial b
  have hab := v_factorial (a+b)
  omega

theorem ones_add_le (a b : Nat) : ones (a+b) ≤ ones a+ones b := by
  have := choose_add a b
  omega
theorem ones_double (a : Nat) : ones (2*a)=ones a := by
  by_cases h : a = 0
  · simp [h]
  · unfold ones
    rw [Nat.digits_base_mul (show 1 < 2 by decide) (by omega : 0<a)]
    simp

/-- Central binomial valuation used as the index scale. -/
theorem central_valuation (m : Nat) : v₂ ((2*m).choose m) = ones m := by
  have h := choose_add m m
  rw [show m+m=2*m by omega,ones_double] at h
  omega

theorem shifted_choose_bound (m j : Nat) (hj : j ≤ m) :
    ones m ≤ v₂ ((2*m-j).choose (m-j)) + ones j := by
  have h := choose_add m (m-j)
  have h' := ones_add_le (2*(m-j)) j
  rw [ones_double] at h'
  rw [show m+(m-j)=2*m-j by omega] at h
  rw [show 2*(m-j)+j=2*m-j by omega] at h'
  omega

theorem v_pow_two (j : Nat) : v₂ (2^j)=j := by
  simp [v₂,Nat.Prime.factorization_pow Nat.prime_two]
private theorem factorial_step (j : Nat) (hj : 0<j) :
    v₂ ((j-1).factorial)+v₂ j+ones j = j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have h := v_factorial (i+1)
  rw [Nat.factorial_succ,v_mul _ _ (by omega) (Nat.factorial_ne_zero i)] at h
  simpa [Nat.add_comm] using h

/-- The numerator of the j-th coefficient in a_(2m+1)(t), in the form
2^(j+1) * choose(2m−j,m−j) * choose(2m+j+1,j−1), has all the displayed
powers of two before division by j. -/
theorem marked_numerator_bound (m j : Nat) (hp : 0<j) (hj : j≤m) :
    ones m + 1 + v₂ ((j-1).factorial) + v₂ j ≤
      v₂ (2^(j+1) * (2*m-j).choose (m-j) * (2*m+j+1).choose (j-1)) := by
  have hA : (2*m-j).choose (m-j)≠0 := (Nat.choose_pos (by omega)).ne'
  have hB : (2*m+j+1).choose (j-1)≠0 := (Nat.choose_pos (by omega)).ne'
  have two : 2^(j+1)≠0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2))
  rw [v_mul _ _ (Nat.mul_ne_zero two hA) hB,v_mul _ _ two hA,v_pow_two]
  have hl := shifted_choose_bound m j hj
  have hf := factorial_step j hp
  omega

/-- If U is the integral Lagrange coefficient after the substitution u=2t,
its 2-adic valuation is at least popcount(m) + 1 + v₂((j−1)!). -/
theorem marked_coefficient_bound (m j U : Nat) (hp : 0<j) (hj : j≤m)
    (repr : j*U=2^(j+1) * (2*m-j).choose (m-j) * (2*m+j+1).choose (j-1)) :
    ones m + 1 + v₂ ((j-1).factorial) ≤ v₂ U := by
  have h0 : U ≠ 0 := by
    intro hz
    rw [hz,Nat.mul_zero] at repr
    have ha := Nat.choose_pos (show m-j ≤ 2*m-j by omega)
    have hb := Nat.choose_pos (show j-1 ≤ 2*m+j+1 by omega)
    have ht : 0 < 2^(j+1) := Nat.pow_pos (by decide : 0<2)
    have := Nat.mul_pos (Nat.mul_pos ht ha) hb
    omega
  have h := marked_numerator_bound m j hp hj
  rw [← repr,v_mul j U (by omega) h0] at h
  omega

#print axioms central_valuation
#print axioms shifted_choose_bound
#print axioms marked_numerator_bound
#print axioms marked_coefficient_bound
end GovernedDiscovery.Hanna
