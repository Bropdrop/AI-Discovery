import Std

namespace A402459.Local

/-- The square component q of a coprime product p*q is the square of gcd(u,q). -/
theorem coprime_nat_factors_square {p q u : Nat} (cop : p.Coprime q)
    (hu : u^2 = p*q) : ∃ z : Nat, z^2 = q := by
  refine ⟨Nat.gcd u q, ?_⟩
  rw [← Nat.pow_gcd_pow, hu, Nat.pow_two, Nat.gcd_mul_right, cop.gcd_eq_one, Nat.one_mul]

private theorem three_dvd_nontrivial_factor {n h : Nat} (hn : 1 < n)
    (factor : n ∣ 3^h) : n%3 = 0 := by
  apply Classical.byContradiction
  intro nonzero
  have cop : (3 : Nat).Coprime n := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec 3 n]
    have cases : n%3 = 1 ∨ n%3 = 2 := by omega
    rcases cases with hr | hr <;> rw [hr] <;> decide
  have := (cop.symm.pow_right h).eq_one_of_dvd factor
  omega

/-- The only natural exponent h for which 3^h+1 is square is h=1. -/
theorem square_power_three_plus_one {z h : Nat} (hz : z^2 = 3^h + 1) : h = 1 := by
  have powerPos : 0 < 3^h := Nat.pow_pos (by decide)
  have zPos : 1 < z := by
    apply Classical.byContradiction
    intro small
    have cases : z = 0 ∨ z = 1 := by omega
    rcases cases with rfl | rfl <;> simp at hz <;> omega
  have product : (z+1)*(z-1) = 3^h := by
    have t := Nat.mul_self_sub_mul_self_eq z 1
    rw [← Nat.pow_two] at t
    omega
  have zEq : z = 2 := by
    apply Classical.byContradiction
    intro different
    have first : z + 1 ∣ 3^h := product ▸ Nat.dvd_mul_right _ _
    have second : z - 1 ∣ 3^h := product ▸ Nat.dvd_mul_left _ _
    have hi := three_dvd_nontrivial_factor (n := z+1) (by omega) first
    have lo := three_dvd_nontrivial_factor (n := z-1) (by omega) second
    omega
  have eqn : 3^h = 3^1 := by subst z; omega
  exact (Nat.pow_right_inj (by decide : 1 < 3)).mp eqn

#print axioms coprime_nat_factors_square
#print axioms square_power_three_plus_one
end A402459.Local
