import HannaCoefficientValuation
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Binary digit-sum weights on integer polynomials

Weighted polynomials are closed under multiplication. Squaring gains a
further factor of two in every positive coefficient: off-diagonal terms
pair by symmetry, and a middle square has twice the weight of its index.
-/

namespace GovernedDiscovery.WeightedPolynomial

open Polynomial
open GovernedDiscovery.Hanna (ones ones_add_le ones_double)

def Weighted (b : Polynomial ℤ) : Prop := ∀ n, (2 : ℤ)^(ones n) ∣ b.coeff n

private theorem ones_pos (n : ℕ) (hn : 0 < n) : 0 < ones n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      decide
    · have hh := ih (n/2) (Nat.div_lt_self hn (by decide)) (by omega)
      unfold ones at *
      rw [Nat.digits_def' (by decide : 1 < 2) hn, List.sum_cons]
      omega

private theorem product_weight (b c : Polynomial ℤ) (hb : Weighted b) (hc : Weighted c)
    (i j : ℕ) : (2:ℤ)^(ones (i+j)) ∣ b.coeff i * c.coeff j := by
  have h := mul_dvd_mul (hb i) (hc j)
  rw [← pow_add] at h
  exact dvd_trans (pow_dvd_pow (2:ℤ) (ones_add_le i j)) h

theorem weighted_mul (b c : Polynomial ℤ) (hb : Weighted b) (hc : Weighted c) :
    Weighted (b*c) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  rw [← Finset.mem_antidiagonal.mp hx]
  exact product_weight b c hb hc x.1 x.2

theorem weighted_pow (b : Polynomial ℤ) (hb : Weighted b) (m : ℕ) : Weighted (b^m) := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, Polynomial.coeff_one]
    split
    · subst n; simp [ones]
    · exact dvd_zero _
  | succ m ih =>
    rw [pow_succ]
    exact weighted_mul _ _ ih hb

/-- The gain at a positive degree in the square of a weighted polynomial. -/
theorem weighted_square (b : Polynomial ℤ) (hb : Weighted b) (n : ℕ) (hn : 0<n) :
    (2 : ℤ)^(ones n+1) ∣ (b^2).coeff n := by
  let s := Finset.antidiagonal n
  let f := fun x : ℕ × ℕ => b.coeff x.1 * b.coeff x.2
  let a := s.filter fun x => x.1 < x.2
  let t := s.filter fun x => ¬x.1 < x.2
  let e := t.filter fun x => x.1 = x.2
  let g := t.filter fun x => ¬x.1 = x.2
  have hsplit : s.sum f = a.sum f + (e.sum f + g.sum f) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun x => x.1 < x.2) f]
    exact congrArg (a.sum f + ·) (Finset.sum_filter_add_sum_filter_not t (fun x => x.1 = x.2) f).symm
  have hpair : a.sum f = g.sum f := by
    refine Finset.sum_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · rintro ⟨i,j⟩ h
      simp [a, s, Finset.mem_antidiagonal] at h
      simp [g,t,s,Finset.mem_antidiagonal]
      omega
    · rintro ⟨i,j⟩ h
      simp [g,t,s,Finset.mem_antidiagonal] at h
      simp [a,s,Finset.mem_antidiagonal]
      omega
    · intros; exact mul_comm _ _
  have ha : (2:ℤ)^(ones n) ∣ a.sum f := by
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ h
    obtain ⟨hij, _⟩ := Finset.mem_filter.mp h
    rw [← Finset.mem_antidiagonal.mp hij]
    exact product_weight b b hb hb i j
  have he : (2:ℤ)^(ones n+1) ∣ e.sum f := by
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ h
    simp [e,t,s,Finset.mem_antidiagonal] at h
    obtain ⟨⟨hs,_⟩, heq⟩ := h
    subst j
    have hn' : n=2*i := by omega
    have hi : 0<i := by omega
    have hd := mul_dvd_mul (hb i) (hb i)
    rw [← pow_add] at hd
    rw [hn',ones_double]
    exact dvd_trans (pow_dvd_pow (2:ℤ) (by have := ones_pos i hi; omega)) hd
  rw [pow_two, Polynomial.coeff_mul]
  change (2:ℤ)^(ones n+1) ∣ s.sum f
  rw [hsplit, ← hpair, show a.sum f + (e.sum f + a.sum f) = a.sum f*2 + e.sum f by omega]
  apply dvd_add _ he
  rw [pow_succ]
  exact mul_dvd_mul ha dvd_rfl

theorem weighted_even_power (b : Polynomial ℤ) (hb : Weighted b) (m j : ℕ) (hj : 0<j) :
    (2 : ℤ)^(ones j+1) ∣ (b^(2*m)).coeff j := by
  rw [Nat.mul_comm 2 m, pow_mul]
  exact weighted_square (b^m) (weighted_pow b hb m) j hj

#print axioms weighted_mul
#print axioms weighted_pow
#print axioms weighted_square
#print axioms weighted_even_power

end GovernedDiscovery.WeightedPolynomial
