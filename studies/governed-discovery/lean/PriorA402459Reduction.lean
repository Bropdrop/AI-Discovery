import Std

namespace A402459

/-- Ternary digit at position j, with the units digit at position zero. -/
def digit (n j : Nat) : Nat := n / 3^j % 3

/-- The ternary word of length L consisting entirely of ones. -/
def repunit (L : Nat) : Nat := (3^L - 1) / 2

/-- An L-place ternary number with digits zero or one is at most 11...11 in base 3. -/
theorem le_repunit_of_digits {n L : Nat} (size : n < 3^L)
    (digits : ∀ j < L, digit n j ≤ 1) : n ≤ repunit L := by
  suffices 2 * n < 3^L by
    unfold repunit
    omega
  induction L generalizing n with
  | zero => simp at size ⊢; omega
  | succ L ih =>
    have tailSize : n / 3 < 3^L := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2
      simpa [Nat.pow_succ] using size
    have tailDigits : ∀ j < L, digit (n / 3) j ≤ 1 := by
      intro j hj
      simpa [digit, Nat.div_div_eq_div_mul, Nat.pow_succ'] using
        digits (j + 1) (by omega)
    have tailBound := ih tailSize tailDigits
    have units : n % 3 ≤ 1 := by simpa [digit] using digits 0 (by omega)
    have split := Nat.mod_add_div n 3
    rw [Nat.pow_succ]
    omega

/-- Increase each of the L ternary digits by one, starting at the units place.
On inputs with digits zero or one, every resulting digit is one or two. -/
def shiftDigits : Nat → Nat → Nat
  | 0, _ => 0
  | L + 1, n => 3 * shiftDigits L (n / 3) + (n % 3 + 1)

theorem repunit_succ (L : Nat) : repunit (L+1) = 3 * repunit L + 1 := by
  have odd : 3^L % 2 = 1 := by
    induction L with
    | zero => decide
    | succ k ih => simp [Nat.pow_succ, Nat.mul_mod, ih]
  simp only [repunit, Nat.pow_succ]
  omega

theorem shiftDigits_eq {L n : Nat} (size : n < 3^L) :
    shiftDigits L n = n + repunit L := by
  induction L generalizing n with
  | zero =>
    have : n = 0 := by simpa using size
    subst n
    decide
  | succ L ih =>
    have tailSize : n / 3 < 3^L := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2
      simpa [Nat.pow_succ] using size
    rw [shiftDigits, ih tailSize, repunit_succ]
    have split := Nat.mod_add_div n 3
    omega

/-- Proposed strengthening of the OEIS question. -/
def lowerHalfConjecture : Prop :=
  ∀ L x y : Nat, 0 < L → 3^(L-1) ≤ x^2 → x^2 ≤ repunit L →
    y^2 = x^2 + repunit L → ∃ j < (L+1)/2, digit (x^2) j = 2

/-- No positive ternary square with digits zero or one can shift to a square. -/
def noSquareShift : Prop :=
  ¬ ∃ L x y : Nat, 0 < L ∧ 3^(L-1) ≤ x^2 ∧ x^2 < 3^L ∧
    (∀ j < L, digit (x^2) j ≤ 1) ∧ y^2 = x^2 + repunit L

theorem noSquareShift_of_lowerHalf (h : lowerHalfConjecture) : noSquareShift := by
  intro ⟨L, x, y, pos, lower, upper, digits, shifted⟩
  obtain ⟨j, jLow, two⟩ := h L x y pos lower (le_repunit_of_digits upper digits) shifted
  have one := digits j (by omega)
  omega

theorem noDigitwiseSquareShift_of_lowerHalf (h : lowerHalfConjecture) :
    ¬ ∃ L x y : Nat, 0 < L ∧ 3^(L-1) ≤ x^2 ∧ x^2 < 3^L ∧
      (∀ j < L, digit (x^2) j ≤ 1) ∧ y^2 = shiftDigits L (x^2) := by
  intro ⟨L, x, y, pos, lower, upper, digits, shifted⟩
  exact noSquareShift_of_lowerHalf h
    ⟨L, x, y, pos, lower, upper, digits, shifted.trans (shiftDigits_eq upper)⟩

#print axioms le_repunit_of_digits
#print axioms repunit_succ
#print axioms shiftDigits_eq
#print axioms noDigitwiseSquareShift_of_lowerHalf
#print axioms noSquareShift_of_lowerHalf

end A402459
