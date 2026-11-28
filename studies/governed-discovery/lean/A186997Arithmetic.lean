import HannaCoefficientValuation
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

namespace GovernedDiscovery.A186997
open GovernedDiscovery.Hanna

theorem cat_nz (n : ℕ) : catalan n ≠ 0 := by
  have h := succ_mul_catalan_eq_centralBinom n
  have pos := Nat.choose_pos (by omega : n ≤ 2*n)
  change (n+1)*catalan n = (2*n).choose n at h
  intro z; rw [z, mul_zero] at h; omega

theorem ones_succ (n : ℕ) : v₂ (n+1) + ones (n+1) = ones n + 1 := by
  have a := v_factorial (n+1)
  rw [Nat.factorial_succ, v_mul _ _ (by omega) (Nat.factorial_ne_zero _)] at a
  have b := v_factorial n
  omega

theorem cat_val (n : ℕ) : v₂ (catalan n) + 1 = ones (n+1) := by
  have h := congrArg v₂ (succ_mul_catalan_eq_centralBinom n)
  change v₂ ((n+1)*catalan n) = v₂ ((2*n).choose n) at h
  rw [v_mul _ _ (by omega) (cat_nz _), central_valuation] at h
  have := ones_succ n
  omega

theorem v_odd (n : ℕ) : v₂ (2*n+1) = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  omega

theorem ones_double_plus_one (n : ℕ) : ones (2*n+1) = ones n+1 := by
  have h := ones_succ (2*n)
  rw [v_odd, ones_double] at h
  omega

private theorem v_twice (k : ℕ) (hk : 0 < k) : v₂ (2*k) = 1 + v₂ k := by
  rw [v_mul _ _ (by decide) (by omega)]
  rw [show v₂ 2 = 1 from Nat.prime_two.factorization_self]

/-- A nonzero coefficient z with M dividing j*z obeys the corresponding
valuation inequality, with no division in the coefficient ring. -/
private theorem weighted_val (M j : ℕ) (z : ℤ) (hM : 0 < M) (hj : 0 < j)
    (hz : z ≠ 0) (dv : (M : ℤ) ∣ (j : ℤ)*z) :
    v₂ M ≤ v₂ j + v₂ z.natAbs := by
  have d := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at d
  have nz := Int.natAbs_ne_zero.mpr hz
  have v := (Nat.factorization_le_iff_dvd (by omega : M ≠ 0) (Nat.mul_ne_zero hj.ne' nz)).mpr d
  have u := v 2
  change v₂ M ≤ v₂ (j*z.natAbs) at u
  rwa [v_mul _ _ hj.ne' nz] at u

theorem int_dvd_pow_iff (z : ℤ) (hz : z ≠ 0) (n : ℕ) :
    (2:ℤ)^n ∣ z ↔ n ≤ v₂ z.natAbs := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
  exact Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)

private theorem tail_order (k j : ℕ) (hk : 0 < k) (hj : 0 < j)
    (z : ℤ) (hz : z ≠ 0) (dv : ((2*k : ℕ):ℤ) ∣ (j:ℤ)*z) :
    ones k + v₂ k + j ≤ v₂ (((catalan (k-1):ℤ)*(2:ℤ)^j*z).natAbs) + v₂ j := by
  have w := weighted_val (2*k) j z (by omega) hj hz dv
  rw [v_twice k hk] at w
  have c := cat_val (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at c
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  change _ ≤ v₂ (catalan (k-1)*2^j*z.natAbs) + v₂ j
  rw [v_mul _ _ (Nat.mul_ne_zero (cat_nz _) (pow_ne_zero _ (by decide))) (Int.natAbs_ne_zero.mpr hz),
    v_mul _ _ (cat_nz _) (pow_ne_zero _ (by decide)), v_pow_two]
  omega

theorem even_degree_tail (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (z : ℤ)
    (dv : ((2*k : ℕ):ℤ) ∣ ((2*l : ℕ):ℤ)*z) :
    (2:ℤ)^(ones (k+l)) ∣ (catalan (k-1):ℤ)*(2:ℤ)^(2*l)*z := by
  by_cases hz : z = 0
  · simp [hz]
  have zn : (catalan (k-1):ℤ)*2^(2*l)*z ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast cat_nz (k-1)) (by positivity)) hz
  apply (int_dvd_pow_iff _ zn _).mpr
  have h := tail_order k (2*l) hk (by omega) z hz dv
  rw [v_twice l hl] at h
  have bound := ones_succ (l-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at bound
  have lower := Nat.digit_sum_le 2 (l-1)
  change ones (l-1) ≤ l-1 at lower
  have upper := ones_add_le k l
  omega

theorem odd_degree_tail (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (z : ℤ)
    (dv : ((2*k : ℕ):ℤ) ∣ ((2*l+1 : ℕ):ℤ)*z) :
    (2:ℤ)^(3+ones (k+l-1)) ∣ (catalan (k-1):ℤ)*(2:ℤ)^(2*l+1)*z := by
  by_cases hz : z = 0
  · simp [hz]
  have zn : (catalan (k-1):ℤ)*2^(2*l+1)*z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast cat_nz (k-1)) (by positivity)) hz
  apply (int_dvd_pow_iff _ zn _).mpr
  have h := tail_order k (2*l+1) hk (by omega) z hz dv
  rw [v_odd] at h
  have bound := ones_succ (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at bound
  have high := ones_add_le (k-1) l
  rw [show k-1+l = k+l-1 by omega] at high
  have low := Nat.digit_sum_le 2 l
  change ones l ≤ l at low
  omega

private theorem divisibility_pair (z : ℤ) (hz : z ≠ 0) (v : ℕ) (e : v₂ z.natAbs = v) :
    (2:ℤ)^v ∣ z ∧ ¬(2:ℤ)^(v+1) ∣ z := by
  rw [int_dvd_pow_iff z hz, int_dvd_pow_iff z hz, e]
  omega

theorem even_leading (h : ℕ) (hh : 0<h) :
    (2:ℤ)^(ones h-1) ∣ (catalan (h-1):ℤ) ∧
      ¬(2:ℤ)^((ones h-1)+1) ∣ (catalan (h-1):ℤ) := by
  apply divisibility_pair _ (by exact_mod_cast cat_nz (h-1))
  have v := cat_val (h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at v
  rw [Int.natAbs_natCast]
  omega

theorem odd_leading (h : ℕ) (hh : 0<h) :
    (2:ℤ)^(2+ones (h-1)) ∣ (catalan (h-1):ℤ)*4*h ∧
      ¬(2:ℤ)^((2+ones (h-1))+1) ∣ (catalan (h-1):ℤ)*4*h := by
  have nonzero : (catalan (h-1):ℤ)*4*h ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast cat_nz (h-1)) (by decide)) (by exact_mod_cast hh.ne')
  apply divisibility_pair _ nonzero
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  change v₂ ((catalan (h-1)*4)*h) = _
  rw [v_mul _ _ (Nat.mul_ne_zero (cat_nz _) (by decide)) hh.ne',
    v_mul _ _ (cat_nz _) (by decide), show v₂ 4 = 2 from v_pow_two 2]
  have c := cat_val (h-1)
  have pred := ones_succ (h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at c pred
  omega

theorem even_u_high (h : ℕ) (hh : 0<h) :
    (2:ℤ)^((ones h-1)+1) ∣ (2:ℤ)^(2*h-1)*(catalan (2*h-1):ℤ) := by
  apply dvd_mul_of_dvd_left _ _
  apply pow_dvd_pow
  have := Nat.digit_sum_le 2 h
  change ones h ≤ h at this
  omega

theorem odd_u_high (h : ℕ) (hh : 0<h) :
    (2:ℤ)^((2+ones (h-1))+1) ∣ (2:ℤ)^(2*h)*(catalan (2*h):ℤ) := by
  by_cases he : h=1
  · subst h
    norm_num [ones, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]
  · apply dvd_mul_of_dvd_left _ _
    apply pow_dvd_pow
    have := Nat.digit_sum_le 2 (h-1)
    change ones (h-1) ≤ h-1 at this
    omega

#print axioms even_degree_tail
#print axioms odd_degree_tail
end GovernedDiscovery.A186997
