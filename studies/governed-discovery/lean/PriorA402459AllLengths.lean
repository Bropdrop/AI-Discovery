import PriorA402459LocalObstruction

namespace A402459.Local

private def goodDigits (n : Nat) : Prop := ∀ j, digit n j ≤ 1

private theorem append_digit {n t : Nat} (hn : goodDigits n) (ht : t ≤ 1) :
    goodDigits (t + 3 * n) := by
  intro j
  cases j with
  | zero => simpa [digit, Nat.mod_eq_of_lt (by omega : t < 3)] using ht
  | succ j =>
    have small : t/3 = 0 := Nat.div_eq_of_lt (by omega)
    simpa [digit, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3), small] using hn j

private def lowerSquare (L x : Nat) : Prop :=
  0 < x ∧ x % 3 = 0 ∧ 3^(L-1) ≤ x^2 ∧ x^2 < 3^L ∧ goodDigits (x^2)

private theorem extend_lower {L x : Nat} (hL : 0 < L) (h : lowerSquare L x) :
    lowerSquare (L+2) (3*x) := by
  obtain ⟨xp, _, lo, hi, gd⟩ := h
  have e : L+2-1 = L-1+2 := by omega
  have grow : (3*x)^2 = 9*x^2 := Nat.mul_pow 3 x 2
  refine ⟨by omega, Nat.mul_mod_right _ _, ?_, ?_, ?_⟩
  · rw [e, Nat.pow_add, grow, Nat.mul_comm 9]
    exact Nat.mul_le_mul_right 9 lo
  · rw [Nat.pow_add, grow, Nat.mul_comm 9]
    exact (Nat.mul_lt_mul_right (by decide : 0 < 9)).mpr hi
  · have appendTwice := append_digit (append_digit gd (by decide : 0 ≤ 1)) (by decide : 0 ≤ 1)
    rw [grow]
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using appendTwice

private theorem seeds : lowerSquare 3 3 ∧ lowerSquare 4 6 := by
  have gd0 : goodDigits 0 := by intro j; simp [digit]
  have gd1 : goodDigits 1 := append_digit gd0 (by decide : 1 ≤ 1)
  have gd4 : goodDigits 4 := append_digit gd1 (by decide : 1 ≤ 1)
  constructor
  · exact ⟨by decide, by decide, by decide, by decide,
      append_digit (append_digit gd1 (by decide : 0 ≤ 1)) (by decide : 0 ≤ 1)⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      append_digit (append_digit gd4 (by decide : 0 ≤ 1)) (by decide : 0 ≤ 1)⟩

private theorem lower_all : ∀ n : Nat, ∃ x, lowerSquare (3+n) x
  | 0 => ⟨3, seeds.1⟩
  | 1 => ⟨6, seeds.2⟩
  | n+2 => by
    obtain ⟨x, hx⟩ := lower_all n
    exact ⟨3*x, extend_lower (L := 3+n) (by omega) hx⟩

/-- Every length L ≥ 3 admits an actual allowed lower square of that length
and one coherent family of residues for the upper root, at all 3-adic precisions.
The integer gap equality for an actual upper square is a separate condition. -/
theorem all_lengths_locally_viable {L : Nat} (hL : 3 ≤ L) :
    ∃ (x : Nat) (Y : Nat → Nat), 0 < x ∧ 3^(L-1) ≤ x^2 ∧ x^2 ≤ repunit L ∧
      (∀ j, digit (x^2) j ≤ 1) ∧
      (∀ k, (Y k)^2 % 3^(k+1) = (x^2 + repunit L) % 3^(k+1)) ∧
      (∀ k, Y (k+1) % 3^(k+1) = Y k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hL
  obtain ⟨x, xp, xmod, lo, hi, digits⟩ := lower_all n
  have hu : (x^2 + repunit (3+n)) % 3 = 1 := by
    rw [Nat.add_mod, Nat.pow_mod, xmod, repunit_unit (by omega)]
  exact ⟨x, unitResidue (x^2 + repunit (3+n)), xp, lo,
    le_repunit_of_digits hi (fun j _ => digits j), digits,
    unitResidue_is_root hu, unitResidue_compatible hu⟩

#print axioms all_lengths_locally_viable

end A402459.Local
