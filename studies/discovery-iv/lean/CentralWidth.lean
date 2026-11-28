import CentralGeometric
import A186997Arithmetic

namespace GovernedDiscovery.CentralGeometric
open Polynomial
open scoped Polynomial
open GovernedDiscovery.Hanna

/-- Center for an arbitrary positive width d+1. -/
noncomputable def widthCenter (d n : ℕ) : ℕ :=
  (((∑ i ∈ Finset.range (d+1), (X : ℕ[X])^i)^n).coeff (d*n/2))

private theorem geometric_coeff (d i : ℕ) :
    (∑ j ∈ Finset.range (d+1), (X : ℕ[X])^j).coeff i = if i≤d then 1 else 0 := by
  simp [finsetSum_coeff,coeff_X_pow]

theorem width_square (d : ℕ) : widthCenter d 2=d+1 := by
  unfold widthCenter
  rw [Nat.mul_div_cancel _ (by decide),pow_two,coeff_mul]
  calc
    _ = ∑ _x ∈ Finset.antidiagonal d, 1 := by
      apply Finset.sum_congr rfl
      intro x hx
      have h := Finset.mem_antidiagonal.mp hx
      rw [geometric_coeff, geometric_coeff,if_pos (by omega),if_pos (by omega)]
      rfl
    _ = d+1 := by simp

private theorem ones_zero_only (n : ℕ) (h : ones n=0) : n=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra nz
    change (Nat.digits 2 n).sum = 0 at h
    rw [Nat.digits_def' (by decide : 1<2) (Nat.pos_of_ne_zero nz),List.sum_cons] at h
    have hh : ones (n/2)=0 := by change (Nat.digits 2 (n/2)).sum=0; omega
    have := ih (n/2) (by omega) hh
    omega

private theorem ones_one_iff (n : ℕ) : ones n=1 ↔ ∃ r, n=2^r := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases odd : n%2=1
      · have e : n=2*(n/2)+1 := by omega
        have q := A186997.ones_double_plus_one (n/2)
        rw [←e,h] at q
        have := ones_zero_only (n/2) (by omega)
        exact ⟨0, by omega⟩
      · have nz : n≠0 := by intro z; subst n; simp [ones] at h
        have e : n=2*(n/2) := by omega
        have q := ones_double (n/2)
        rw [←e,h] at q
        obtain ⟨r,hr⟩ := ih (n/2) (by omega) q.symm
        exact ⟨r+1,by rw [pow_succ, ←hr]; omega⟩
  · rintro ⟨r,rfl⟩
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ,Nat.mul_comm,ones_double,ih]

/-- The conjectured digit formula holds in every even degree exactly at power-of-two widths.
Every other width fails at exponent two. -/
theorem all_widths_iff (d : ℕ) :
    (∀ m : ℕ, (widthCenter d (2*m)).factorization 2=ones (d*m)) ↔
       ∃ r : ℕ, d+1=2^r := by
  constructor
  · intro h
    have eq := h 1
    simp only [Nat.mul_one,width_square] at eq
    have add := A186997.ones_succ d
    change (d+1).factorization 2 + ones (d+1) = _ at add
    exact (ones_one_iff (d+1)).mp (by omega)
  · rintro ⟨r,hr⟩ m
    have hd : d=2^r-1 := by omega
    have w : widthCenter d (2*m)=centralCoeff r (2*m) := by
      simp only [widthCenter,centralCoeff,←hr,Nat.add_sub_cancel]
    rw [w,hd]
    exact (central_even r m).2

#print axioms all_widths_iff
end GovernedDiscovery.CentralGeometric
