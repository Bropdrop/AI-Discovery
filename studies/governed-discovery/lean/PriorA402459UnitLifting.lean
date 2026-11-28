import Std

namespace A402459.Local

/-- One more than the length-k ternary repunit. -/
def rootExponent : Nat → Nat
  | 0 => 1
  | k + 1 => rootExponent k + 3^k

private theorem twice_rootExponent (k : Nat) : rootExponent k * 2 = 3^k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [rootExponent, Nat.pow_succ]
    omega

/-- Every unit congruent to 1 modulo 3 satisfies this power congruence.
The witness records the integral quotient explicitly. -/
theorem unit_power {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    ∃ q : Nat, a^(3^k) = 1 + 3^(k+1) * q := by
  induction k with
  | zero =>
    refine ⟨a / 3, ?_⟩
    simpa [ha] using (Nat.mod_add_div a 3).symm
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + 3 * 3^k * q^2 + 3 * (3^k)^2 * q^3, ?_⟩
    rw [Nat.pow_succ 3 k, Nat.pow_mul, hq]
    simp only [Nat.pow_succ 3 (k+1), Nat.pow_succ 3 k]
    grind

/-- The representative before reduction modulo 3^(k+1). -/
def unitRoot (a k : Nat) : Nat := a ^ rootExponent k

theorem unitRoot_is_root {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    (unitRoot a k)^2 % 3^(k+1) = a % 3^(k+1) := by
  obtain ⟨q, hq⟩ := unit_power ha k
  unfold unitRoot
  rw [← Nat.pow_mul, twice_rootExponent, Nat.pow_succ, hq]
  rw [show (1 + 3^(k+1) * q) * a = a + 3^(k+1) * (q * a) by grind]
  exact Nat.add_mul_mod_self_left _ _ _

theorem unitRoot_compatible {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    unitRoot a (k+1) % 3^(k+1) = unitRoot a k % 3^(k+1) := by
  obtain ⟨q, hq⟩ := unit_power ha k
  unfold unitRoot
  rw [rootExponent, Nat.pow_add, hq]
  rw [show a^rootExponent k * (1 + 3^(k+1) * q) =
    a^rootExponent k + 3^(k+1) * (q * a^rootExponent k) by grind]
  exact Nat.add_mul_mod_self_left _ _ _

/-- The normalized positive-sign branch of compatible square roots, modulo 3^(k+1). -/
def unitResidue (a k : Nat) : Nat := unitRoot a k % 3^(k+1)

theorem unitResidue_is_root {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    (unitResidue a k)^2 % 3^(k+1) = a % 3^(k+1) := by
  unfold unitResidue
  rw [← Nat.pow_mod]
  exact unitRoot_is_root ha k

theorem unitResidue_compatible {a : Nat} (ha : a % 3 = 1) (k : Nat) :
    unitResidue a (k+1) % 3^(k+1) = unitResidue a k := by
  unfold unitResidue
  rw [Nat.mod_mod_of_dvd _ (show 3^(k+1) ∣ 3^(k+1+1) by
    rw [Nat.pow_succ 3 (k+1)]
    exact Nat.dvd_mul_right _ _)]
  exact unitRoot_compatible ha k

#print axioms unit_power
#print axioms unitResidue_is_root
#print axioms unitResidue_compatible

end A402459.Local
