import Mathlib.Data.Nat.Choose.Factorization

/-! Legendre's formula for the prime-power-arity Fuss–Catalan closed form. -/

namespace GovernedDiscovery.Fuss

/-- The conventional Fuss–Catalan closed form in its denominator q*n+1 form. -/
def number (q n : ℕ) : ℕ := (q*n+1).choose n / (q*n+1)

theorem denominator_dvd (q n : ℕ) : q*n+1 ∣ (q*n+1).choose n := by
  cases n with
  | zero => simp
  | succ m =>
    have cop : (q*(m+1)+1).Coprime (m+1) :=
      (Nat.coprime_mul_right_add_left 1 (m+1) q).2 (Nat.coprime_one_left _)
    apply cop.dvd_of_dvd_mul_right
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _

private theorem digit_sum_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p-1)*n.factorial.factorization p + (p.digits n).sum = n := by
  rw [Nat.sub_one_mul_factorization_factorial hp]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

private theorem digit_sum_choose {p N n : ℕ} (hp : p.Prime) (hn : n ≤ N) :
    (p-1)*(N.choose n).factorization p + (p.digits N).sum =
      (p.digits n).sum + (p.digits (N-n)).sum := by
  have h := congrArg (fun m : ℕ => m.factorization p) (Nat.choose_mul_factorial_mul_factorial hn)
  have nz := Nat.choose_ne_zero hn
  have h' : (N.choose n).factorization p + n.factorial.factorization p +
      (N-n).factorial.factorization p = N.factorial.factorization p := by
    simpa only [Nat.factorization_mul (mul_ne_zero nz (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), Nat.factorization_mul nz (Nat.factorial_ne_zero _),
      Finsupp.coe_add, Pi.add_apply] using h
  have scaled := congrArg ((p-1)*·) h'
  simp only [Nat.mul_add] at scaled
  have hn' := digit_sum_factorial hp n
  have hN := digit_sum_factorial hp N
  have hd := digit_sum_factorial hp (N-n)
  omega

private theorem digit_sum_shift {p : ℕ} (hp : p.Prime) (r n : ℕ) :
    (p.digits (p^(r+1)*n+1)).sum = (p.digits n).sum+1 := by
  rw [pow_succ', Nat.mul_assoc, Nat.add_comm, Nat.digits_add p hp.one_lt 1 _ hp.one_lt
    (Or.inl one_ne_zero), List.sum_cons, Nat.add_comm]
  by_cases h : n=0
  · simp [h]
  · simp [Nat.digits_base_pow_mul hp.one_lt (Nat.pos_of_ne_zero h)]

/-- At each positive prime-power arity the valuation is determined by the
digit sum of just (q−1)n+1. Natural factorization at p is v_p. -/
theorem digit_sum_valuation {p : ℕ} (hp : p.Prime) (r n : ℕ) :
    (p-1)*(number (p^(r+1)) n).factorization p + 1 =
      (p.digits ((p^(r+1)-1)*n+1)).sum := by
  let q := p^(r+1)
  have hq : 0 < q := pow_pos hp.pos _
  have hsub : (q-1)*n+n=q*n := by
    calc
      _ = (q-1+1)*n := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hn : n ≤ q*n+1 := by omega
  have nd : ¬ p ∣ q*n+1 := by
    have hqd : p ∣ q := dvd_pow_self p (Nat.succ_ne_zero _)
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right
      (hqd.trans (dvd_mul_right q n))).mpr h)
  have val : (number q n).factorization p = ((q*n+1).choose n).factorization p := by
    simp [number, Nat.factorization_div (denominator_dvd q n), Nat.factorization_eq_zero_of_not_dvd nd]
  change (p-1)*(number q n).factorization p+1=_
  rw [val]
  have dig := digit_sum_choose hp hn
  have shift := digit_sum_shift hp r n
  change (p.digits (q*n+1)).sum = (p.digits n).sum+1 at shift
  have rem : q*n+1-n = (q-1)*n+1 := by omega
  rw [shift,rem] at dig
  change (p-1)*((q*n+1).choose n).factorization p+1 = (p.digits ((q-1)*n+1)).sum
  omega

/-- A digit-sum threshold decides divisibility by every p^k, among all indices. -/
theorem pow_dvd_iff_digits {p : ℕ} (hp : p.Prime) (r n k : ℕ) :
    p^k ∣ number (p^(r+1)) n ↔
      (p-1)*k+1 ≤ (p.digits ((p^(r+1)-1)*n+1)).sum := by
  let q := p^(r+1)
  have hq : 0 < q := pow_pos hp.pos _
  have hchoose : (q*n+1).choose n ≠ 0 :=
    Nat.choose_ne_zero (by have := Nat.le_mul_of_pos_left n hq; omega)
  have nz : number q n ≠ 0 := by
    intro z
    have h := Nat.div_mul_cancel (denominator_dvd q n)
    change number q n * (q*n+1) = _ at h
    rw [z, zero_mul] at h
    exact hchoose h.symm
  rw [hp.pow_dvd_iff_le_factorization nz, ← digit_sum_valuation hp r n,
    Nat.add_le_add_iff_right]
  have pp := hp.one_lt
  exact ⟨Nat.mul_le_mul_left _, fun h => Nat.le_of_mul_le_mul_left h (by omega)⟩

#print axioms digit_sum_valuation
#print axioms pow_dvd_iff_digits

end GovernedDiscovery.Fuss
