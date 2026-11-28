import Mathlib.Data.Nat.Choose.Factorization

/-!
# A marked summand in the base-p digit-sum bound

Writing s(n) for the base-p digit sum, passing from k to k-1 records the
factorization of k via s(k-1)+1 = s(k)+(p-1)v_p(k). Thus the defect in the
marked digit bound is exactly (p-1) times the order of a shifted binomial.
-/

namespace GovernedDiscovery.MarkedDigitCarry

def digitSum (p n : ℕ) : ℕ := (p.digits n).sum

private theorem val_mul (p a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization p = a.factorization p + b.factorization p := by
  simp [Nat.factorization_mul ha hb]

theorem factorial_identity {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p-1) * n.factorial.factorization p + digitSum p n = n := by
  have h := Nat.sub_one_mul_factorization_factorial (n:=n) hp
  have hs := Nat.digit_sum_le p n
  unfold digitSum
  omega

/-- The carry defect, with no truncated subtraction in its statement. -/
theorem binomial_digit_identity {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (p-1) * ((a+b).choose b).factorization p + digitSum p (a+b) =
      digitSum p a + digitSum p b := by
  have eq := congrArg (fun n : ℕ => n.factorization p) (Nat.add_choose_mul_factorial_mul_factorial a b)
  have hc : (a+b).choose b ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [val_mul _ _ _ (Nat.mul_ne_zero hc (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b),
    val_mul _ _ _ hc (Nat.factorial_ne_zero a)] at eq
  have heq := congrArg (fun c : ℕ => (p-1)*c) eq
  simp only [Nat.mul_add] at heq
  have ha := factorial_identity hp a
  have hb := factorial_identity hp b
  have hab := factorial_identity hp (a+b)
  omega

theorem digit_sum_succ {p : ℕ} (hp : p.Prime) (n : ℕ) :
    digitSum p (n+1) + (p-1)*(n+1).factorization p = digitSum p n + 1 := by
  have h := factorial_identity hp (n+1)
  rw [Nat.factorial_succ, val_mul _ _ _ (by omega) (Nat.factorial_ne_zero _), Nat.mul_add] at h
  have hb := factorial_identity hp n
  omega

/-- The cost of marking a positive input k in k+l is paid by the carries
when adding (k-1) and l. The nonnegative slack is given exactly. -/
theorem marked_carry_identity {p : ℕ} (hp : p.Prime) (k l : ℕ) (hk : 0 < k) :
    digitSum p (k+l) + (p-1)*(k+l).factorization p +
      (p-1)*((k-1+l).choose l).factorization p =
    digitSum p k + (p-1)*k.factorization p + digitSum p l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have ht := digit_sum_succ hp t
  have htl := digit_sum_succ hp (t+l)
  have hb := binomial_digit_identity hp t l
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_right]
  rw [show t+1+l=t+l+1 by omega]
  omega

/-- Less weight can be placed on the order of the marked input. This common
unweighted form includes zero for the unmarked input l. -/
theorem marked_carry_bound {p : ℕ} (hp : p.Prime) (k l : ℕ) (hk : 0 < k) :
    digitSum p (k+l) + (k+l).factorization p ≤
      digitSum p k + k.factorization p + digitSum p l := by
  have m := marked_carry_identity hp k l hk
  have b := binomial_digit_identity hp k l
  by_cases h : (k+l).factorization p ≤ k.factorization p
  · omega
  · let a := k.factorization p
    let c := (k+l).factorization p
    have hac : a ≤ c := by omega
    have ht := Nat.mul_le_mul_left (p-2) hac
    have heq : p-1=(p-2)+1 := by have := hp.two_le; omega
    rw [heq] at m
    simp only [Nat.add_mul,Nat.one_mul] at m
    change (p-2)*k.factorization p ≤ (p-2)*(k+l).factorization p at ht
    omega

#print axioms binomial_digit_identity
#print axioms marked_carry_identity
#print axioms marked_carry_bound

end GovernedDiscovery.MarkedDigitCarry
