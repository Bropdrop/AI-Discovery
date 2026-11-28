import PriorA402459UnitLifting

namespace A402459.Local

private theorem dvd_sub_of_same_remainder {a b m : Nat} (h : a % m = b % m) :
    m ∣ a - b := by
  refine ⟨a/m - b/m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have ha := Nat.mod_add_div a m
  have hb := Nat.mod_add_div b m
  omega

private theorem three_dvd_next_power (k : Nat) : 3 ∣ 3^(k+1) := by
  rw [Nat.pow_succ]
  exact Nat.dvd_mul_left _ _

/-- Normalized roots on the same nonzero branch modulo 3 coincide. -/
theorem same_sign_unique {k x y : Nat} (hx : x < 3^k) (hy : y < 3^k)
    (sameSquare : x^2 % 3^k = y^2 % 3^k) (sameSign : x % 3 = y % 3)
    (unit : x % 3 ≠ 0) : x = y := by
  have cop : (3^k).Coprime (x+y) := by
    apply Nat.Coprime.pow_left
    unfold Nat.Coprime
    rw [Nat.gcd_rec 3 (x+y)]
    have nonzero : (x+y)%3 = 1 ∨ (x+y)%3 = 2 := by omega
    rcases nonzero with h | h <;> rw [h] <;> decide
  have oneWay {u v : Nat} (hu : u < 3^k) (hc : (3^k).Coprime (u+v))
      (he : u^2 % 3^k = v^2 % 3^k) : u ≤ v := by
    have hd := dvd_sub_of_same_remainder he
    simp only [Nat.pow_two, Nat.mul_self_sub_mul_self_eq] at hd
    have factor := hc.dvd_of_dvd_mul_left hd
    apply Classical.byContradiction
    intro hn
    have hpos : 0 < u-v := by omega
    have hlarge := Nat.le_of_dvd hpos factor
    omega
  have h₁ := oneWay hx cop sameSquare
  have h₂ := oneWay hy (by simpa [Nat.add_comm] using cop) sameSquare.symm
  omega

theorem unitResidue_sign {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    unitResidue a k % 3 = 1 := by
  induction k with
  | zero => simpa [unitResidue, unitRoot, rootExponent] using ha
  | succ k ih =>
    rw [← Nat.mod_mod_of_dvd _ (three_dvd_next_power k), unitResidue_compatible ha]
    exact ih

private theorem neg_square_mod {m r : Nat} (h : r ≤ m) :
    (m-r)^2 % m = r^2 % m := by
  generalize hs : m-r = s
  have hm : m = s+r := by omega
  refine Nat.mod_eq_mod_iff.mpr ⟨2*r,m,?_⟩
  rw [hm]
  grind

/-- There are precisely two distinct roots modulo 3^(k+1) for a value congruent to 1
modulo 3. The roots have residues 1 and 2 modulo 3 respectively. -/
theorem exactly_two_unit_roots {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    ∃ p q : Nat, p % 3 = 1 ∧ q % 3 = 2 ∧ p ≠ q ∧
      ∀ z : Nat, (z < 3^(k+1) ∧ z^2 % 3^(k+1) = a % 3^(k+1)) ↔ z = p ∨ z = q := by
  let m := 3^(k+1)
  let p := unitResidue a k
  let q := m-p
  have bnd : p < m := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have pSign : p%3 = 1 := unitResidue_sign ha k
  have mZero : m%3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (three_dvd_next_power k)
  have qSign : q%3 = 2 := by dsimp [q]; omega
  have qBnd : q < m := by dsimp [q]; omega
  have pSquare : p^2 % m = a % m := unitResidue_is_root ha k
  have qSquare : q^2 % m = a % m := (neg_square_mod (Nat.le_of_lt bnd)).trans pSquare
  refine ⟨p, q, pSign, qSign, by omega, ?_⟩
  intro z
  constructor
  · rintro ⟨h, square⟩
    have modThree : z^2 % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd (z^2) (three_dvd_next_power k), square,
        Nat.mod_mod_of_dvd a (three_dvd_next_power k), ha]
    have unit : z%3 ≠ 0 := by
      intro hz
      rw [Nat.pow_mod, hz] at modThree
      contradiction
    by_cases sign : z % 3 = 1
    · exact Or.inl (same_sign_unique h bnd (square.trans pSquare.symm)
        (sign.trans pSign.symm) unit)
    · exact Or.inr (same_sign_unique h qBnd (square.trans qSquare.symm) (by omega) unit)
  · rintro (rfl | rfl)
    · exact ⟨bnd, pSquare⟩
    · exact ⟨qBnd, qSquare⟩

#print axioms same_sign_unique
#print axioms unitResidue_sign
#print axioms exactly_two_unit_roots
end A402459.Local
