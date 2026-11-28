import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Least nonnegative coefficient representatives for modular polynomial drivers. -/

namespace GovernedDiscovery.CanonicalDriver

/-- The period of multiplication by c^j in the additive group modulo m. -/
def period (m c j : ℕ) : ℕ := m / m.gcd (c^j)

theorem period_pos {m : ℕ} (hm : 0<m) (c j : ℕ) : 0 < period m c j :=
  Nat.div_gcd_pos_of_pos_left _ hm

theorem period_le (m c j : ℕ) : period m c j ≤ m := Nat.div_le_self _ _

/-- Equality of weighted values is exactly congruence at the period. -/
theorem scalar_iff {m : ℕ} (hm : 0<m) (c x y : ZMod m) (j : ℕ) :
    c^j*x = c^j*y ↔ x.val % period m c.val j = y.val % period m c.val j := by
  let : NeZero m := ⟨hm.ne'⟩
  let v := c.val^j
  have move (z : ZMod m) : ((v*z.val : ℕ) : ZMod m) = c^j*z := by
    simp [v]
  rw [← move x, ← move y, ZMod.natCast_eq_natCast_iff]
  change Nat.ModEq m (v*x.val) (v*y.val) ↔ Nat.ModEq (m/m.gcd v) x.val y.val
  constructor
  · exact Nat.ModEq.cancel_left_div_gcd hm
  · intro h
    have multiple : m ∣ v*(m/m.gcd v) := by
      have h' := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right m v) (m/m.gcd v)
      rwa [Nat.mul_comm (m.gcd v),Nat.div_mul_cancel (Nat.gcd_dvd_left m v)] at h'
    exact (h.mul_left' v).of_dvd multiple

/-- Replace coefficient j by its least natural residue at period(m,c,j). -/
noncomputable def canonical (m : ℕ) (P : Polynomial (ZMod m)) : Polynomial (ZMod m) :=
  ∑ j ∈ P.support, Polynomial.monomial j
    (((P.coeff j).val % period m (P.coeff 0).val j : ℕ) : ZMod m)

theorem canonical_coeff (m : ℕ) (P : Polynomial (ZMod m)) (j : ℕ) :
    (canonical m P).coeff j = (((P.coeff j).val % period m (P.coeff 0).val j : ℕ) : ZMod m) := by
  classical
  simp only [canonical, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases mem : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ neq; simp [neq]
    · exact fun h => (h mem).elim
  · have zero := Polynomial.notMem_support_iff.mp mem
    rw [zero, ZMod.val_zero,Nat.zero_mod,Nat.cast_zero]
    exact Finset.sum_eq_zero fun k hk => by simp [show k≠j by rintro rfl; exact mem hk]

theorem canonical_coeff_val {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) (j : ℕ) :
    ((canonical m P).coeff j).val = (P.coeff j).val % period m (P.coeff 0).val j := by
  rw [canonical_coeff]
  exact ZMod.val_natCast_of_lt ((Nat.mod_lt _ (period_pos hm _ _)).trans_le (period_le ..))

theorem canonical_coeff_val_lt {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) (j : ℕ) :
    ((canonical m P).coeff j).val < period m (P.coeff 0).val j := by
  rw [canonical_coeff_val hm]
  exact Nat.mod_lt _ (period_pos hm _ _)

theorem canonical_constant {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) :
    (canonical m P).coeff 0 = P.coeff 0 := by
  let : NeZero m := ⟨hm.ne'⟩
  simp [canonical_coeff,period]

theorem canonical_natDegree_le (m : ℕ) (P : Polynomial (ZMod m)) :
    (canonical m P).natDegree ≤ P.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [canonical_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hn]
  simp

theorem canonical_weighted {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) (j : ℕ) :
    ((canonical m P).coeff 0)^j * (canonical m P).coeff j = (P.coeff 0)^j * P.coeff j := by
  rw [canonical_constant hm,scalar_iff hm,canonical_coeff_val hm,Nat.mod_mod]

theorem canonical_eq_iff_weighted {m : ℕ} (hm : 0<m) (P Q : Polynomial (ZMod m)) :
    canonical m P = canonical m Q ↔
      ∀ j, (P.coeff 0)^j * P.coeff j = (Q.coeff 0)^j * Q.coeff j := by
  constructor
  · intro h j
    rw [← canonical_weighted hm P j, ← canonical_weighted hm Q j, h]
  · intro h
    have slope : P.coeff 0=Q.coeff 0 := by simpa using h 0
    ext j
    have equal := h j
    rw [slope,scalar_iff hm] at equal
    simp only [canonical_coeff,slope,equal]

theorem canonical_idempotent {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) :
    canonical m (canonical m P) = canonical m P :=
  (canonical_eq_iff_weighted hm _ _).mpr (canonical_weighted hm P)

/-- This characterizes the unique reduced polynomial in every weighted equivalence class. -/
theorem canonical_fixed_iff {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) :
    canonical m P=P ↔ ∀ j, (P.coeff j).val < period m (P.coeff 0).val j := by
  let : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro h j
    simpa only [h] using canonical_coeff_val_lt hm P j
  · intro h
    ext j
    rw [canonical_coeff,Nat.mod_eq_of_lt (h j),ZMod.natCast_zmod_val]

theorem unit_fixed {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) (hu : IsUnit (P.coeff 0)) :
    canonical m P = P := by
  let : NeZero m := ⟨hm.ne'⟩
  apply (canonical_fixed_iff hm P).mpr
  obtain ⟨u,hu⟩ := hu
  have cop : Nat.Coprime (P.coeff 0).val m := hu ▸ ZMod.val_coe_unit_coprime u
  intro j
  simp [period,(cop.pow_left j).symm.gcd_eq_one,ZMod.val_lt]

theorem zero_slope {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) (hz : P.coeff 0=0) :
    canonical m P = 0 := by
  ext j
  cases j with
  | zero => simp [canonical_constant hm,hz]
  | succ j => simp [canonical_coeff,period,hz,Nat.div_self hm,Nat.mod_one]

#print axioms scalar_iff
#print axioms canonical_eq_iff_weighted
#print axioms canonical_fixed_iff
#print axioms canonical_idempotent
#print axioms unit_fixed
#print axioms zero_slope

end GovernedDiscovery.CanonicalDriver
