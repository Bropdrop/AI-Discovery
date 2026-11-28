import PriorA402459Reduction
import PriorA402459UnitLifting

namespace A402459.Local

theorem twice_repunit (k : Nat) : 2 * repunit k + 1 = 3^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [repunit_succ, Nat.pow_succ]; omega

theorem repunit_append (k t : Nat) : repunit (k + t) = repunit k + 3^k * repunit t := by
  induction k with
  | zero => simp [repunit]
  | succ k ih =>
    rw [Nat.succ_add, repunit_succ, ih, repunit_succ, Nat.pow_succ']
    grind

theorem repunit_mod {k L : Nat} (h : k ≤ L) : repunit L % 3^k = repunit k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [repunit_append, Nat.add_mul_mod_self_left]
  have twice := twice_repunit k
  exact Nat.mod_eq_of_lt (by omega)

theorem repunit_unit {L : Nat} (h : 0 < L) : repunit L % 3 = 1 := by
  exact repunit_mod (show 1 ≤ L from h)

/-- Even without digit restrictions, every square-gap pair must satisfy 3 ∣ x. -/
theorem square_gap_mod_three {x y L : Nat} (hL : 0 < L)
    (h : y^2 % 3 = (x^2 + repunit L) % 3) : x % 3 = 0 ∧ y % 3 ≠ 0 := by
  have tab : ∀ a b : Fin 3, b.val^2 % 3 = (a.val^2 + 1) % 3 →
      a.val = 0 ∧ b.val ≠ 0 := by decide
  apply tab ⟨x % 3, Nat.mod_lt _ (by decide)⟩ ⟨y % 3, Nat.mod_lt _ (by decide)⟩
  simp only
  rw [Nat.add_mod, repunit_unit hL, Nat.pow_mod x 2 3, Nat.pow_mod y 2 3] at h
  simpa only [Nat.mod_add_mod] using h

/-- At precision 9 the last two digits of the lower square must both be zero.
The upper root has residue 2 or 7 modulo 9. -/
theorem square_gap_mod_nine {x y L : Nat} (hL : 2 ≤ L)
    (h : y^2 % 9 = (x^2 + repunit L) % 9) :
    x^2 % 9 = 0 ∧ (y % 9 = 2 ∨ y % 9 = 7) := by
  have hu : repunit L % 9 = 4 := repunit_mod hL
  have tab : ∀ a b : Fin 9, b.val^2 % 9 = (a.val^2 + 4) % 9 →
      a.val^2 % 9 = 0 ∧ (b.val = 2 ∨ b.val = 7) := by decide
  rw [Nat.pow_mod x 2 9]
  apply tab ⟨x % 9, Nat.mod_lt _ (by decide)⟩ ⟨y % 9, Nat.mod_lt _ (by decide)⟩
  simp only
  rw [Nat.add_mod, hu, Nat.pow_mod x 2 9, Nat.pow_mod y 2 9] at h
  simpa only [Nat.mod_add_mod] using h

/-- A zero final ternary digit is sufficient for the shifted word to be a square
at every precision. This root uses the representative congruent to 1 modulo 3. -/
def shiftedRoot (w k : Nat) : Nat := unitResidue (w + repunit (k+1)) k

theorem shiftedRoot_is_root {w : Nat} (hw : w % 3 = 0) (k : Nat) :
    (shiftedRoot w k)^2 % 3^(k+1) = (w + repunit (k+1)) % 3^(k+1) := by
  apply unitResidue_is_root
  rw [Nat.add_mod, hw, repunit_unit (by omega)]

theorem shiftedRoot_compatible {w : Nat} (hw : w % 3 = 0) (k : Nat) :
    shiftedRoot w (k+1) % 3^(k+1) = shiftedRoot w k := by
  unfold shiftedRoot
  have unit : (w + repunit (k+1+1)) % 3 = 1 := by
    rw [Nat.add_mod, hw, repunit_unit (by omega)]
  rw [unitResidue_compatible unit]
  unfold unitResidue unitRoot
  have same : (w + repunit (k+1+1)) % 3^(k+1) = (w + repunit (k+1)) % 3^(k+1) := by
    rw [Nat.add_mod, repunit_mod (by omega), Nat.mod_add_mod]
  rw [Nat.pow_mod, same, ← Nat.pow_mod]

/-- A nonzero word with first 1 in place 2s, s>0, gives a simultaneous solution
modulo 3^(k+1) at every precision, using coherent roots of the fixed word
and of the word shifted by a length-L repunit. -/
theorem pair_for_even_valuation {a s : Nat} (ha : a % 3 = 1) (hs : 0 < s)
    (k L : Nat) (hL : k+1 ≤ L) :
    let w := (3^s)^2 * a
    ((3^s * unitResidue a k)^2 % 3^(k+1) = w % 3^(k+1)) ∧
      ((shiftedRoot w k)^2 % 3^(k+1) = (w + repunit L) % 3^(k+1)) := by
  dsimp only
  have pw : 3^s % 3 = 0 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [Nat.pow_succ, Nat.mul_mod]
    simp
  have hw : ((3^s)^2 * a) % 3 = 0 := by
    rw [Nat.mul_mod, Nat.pow_mod, pw]
    simp
  constructor
  · rw [Nat.mul_pow, Nat.mul_mod, unitResidue_is_root ha, ← Nat.mul_mod]
  · rw [shiftedRoot_is_root hw, Nat.add_mod _ (repunit L), repunit_mod hL,
        Nat.mod_add_mod]

#print axioms twice_repunit
#print axioms repunit_mod
#print axioms square_gap_mod_three
#print axioms square_gap_mod_nine
#print axioms shiftedRoot_is_root
#print axioms shiftedRoot_compatible
#print axioms pair_for_even_valuation

end A402459.Local
