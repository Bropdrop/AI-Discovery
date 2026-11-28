import SharpArity
import Mathlib.Data.Nat.Choose.Lucas

/-! A finite initial gap detects repunit support for every integer modulus. -/
namespace GovernedDiscovery
open GeneralizedParity PowerSeries

private theorem power_local {R : Type*} [CommSemiring R] (a b : PowerSeries R) (d n : ℕ)
    (agree : ∀ j ≤ n, coeff j a = coeff j b) : coeff n (a^d) = coeff n (b^d) := by
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.prod_congr rfl
  intro i hi
  apply agree
  rw [← (Finset.mem_finsuppAntidiag.mp hv).1]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) hi

theorem coeff_one_plus_X_pow {R : Type*} [CommSemiring R] (d n : ℕ) :
    coeff n ((1 + X : PowerSeries R)^d) = (d.choose n : R) := by
  induction d generalizing n with
  | zero =>
    cases n <;> simp [PowerSeries.coeff_one]
  | succ d ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [pow_succ, mul_add, mul_one, map_add, coeff_succ_mul_X, ih, ih,
        Nat.choose_succ_succ, Nat.cast_add, add_comm]

private theorem coeffs_start {R : Type*} [CommSemiring R] (d : ℕ) (B : PowerSeries R)
    (eqn : B = 1 + X * B^d) :
    coeff 0 B = 1 ∧ coeff 1 B = 1 := by
  have hz : constantCoeff B = 1 := by
    simpa using congrArg constantCoeff eqn
  refine ⟨by simpa [coeff_zero_eq_constantCoeff] using hz, ?_⟩
  simpa [coeff_succ_X_mul, coeff_one, coeff_zero_eq_constantCoeff, hz] using
    congrArg (coeff (0+1)) eqn

/-- Up to the first coefficient which leaves the gap, the binomial row specifies
the next coefficient over any commutative semiring. -/
theorem gap_successor {R : Type*} [CommSemiring R] (d j : ℕ) (B : PowerSeries R)
    (eqn : B = 1 + X * B^d) (gap : ∀ n, 2 ≤ n → n ≤ j → coeff n B = 0) :
    coeff (j+1) B = (d.choose j : R) := by
  have start := coeffs_start d B eqn
  have agrees (i : ℕ) (hi : i ≤ j) : coeff i B = coeff i (1+X) := by
    cases i with
    | zero => simpa using start.1
    | succ i =>
      cases i with
      | zero => simpa [coeff_one] using start.2
      | succ i => simpa [coeff_X, coeff_one] using gap (i+2) (by omega) hi
  calc
    coeff (j+1) B = coeff j (B^d) := by
      simpa [coeff_one, coeff_succ_X_mul] using congrArg (coeff (j+1)) eqn
    _ = coeff j ((1+X : PowerSeries R)^d) := power_local _ _ _ _ agrees
    _ = _ := coeff_one_plus_X_pow d j

/-- The first block of zeros is equivalent to the vanishing of exactly the
interior binomial coefficients tested in that block. -/
theorem prefix_iff_binomial {R : Type*} [CommSemiring R] (d N : ℕ) (B : PowerSeries R)
    (eqn : B = 1 + X * B^d) :
    (∀ j, 1 ≤ j → j ≤ N → coeff (j+1) B = 0) ↔
    (∀ j, 1 ≤ j → j ≤ N → (d.choose j : R) = 0) := by
  constructor
  · intro h j hj hjN
    rw [← gap_successor d j B eqn]
    · exact h j hj hjN
    · intro i hi hij
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact h k (by omega) (by omega)
  · intro h j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj hjN
      rw [gap_successor d j B eqn]
      · exact h j hj hjN
      · intro i hi hij
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact ih k (by omega) (by omega) (by omega)

private theorem no_repunit_in_gap {d n : ℕ} (h : 1 < n) (hn : n ≤ d) :
    ¬ ∃ k, n = repunitIndex d k := by
  rintro ⟨k, rfl⟩
  cases k with
  | zero => simp [repunitIndex] at h
  | succ k =>
    cases k with
    | zero => simp [repunitIndex] at h
    | succ k =>
      have pos : 0 < repunitIndex d (k+1) := by simp [repunitIndex]
      have lower := Nat.le_mul_of_pos_right d pos
      change d * repunitIndex d (k+1) + 1 ≤ d at hn
      omega

/-- Just the first gap detects both primality of the modulus and its relation
to the arity. Vanishing of the gap also suffices for the entire infinite support. -/
theorem gap_iff_prime_power (m d : ℕ) (hm : 1 < m) (hd : 1 < d)
    (B : PowerSeries (ZMod m)) (eqn : B = 1 + X * B^d) :
    (∀ j, 1 ≤ j → j < d → coeff (j+1) B = 0) ↔ m.Prime ∧ ∃ r : ℕ, d = m^r := by
  constructor
  · intro gap
    have bins := (prefix_iff_binomial d (d-1) B eqn).mp (fun j hj hjd => gap j hj (by omega))
    have divides : m ∣ (Finset.Icc 1 (d-1)).gcd d.choose := by
      apply Finset.dvd_gcd_iff.mpr
      intro j hj
      exact (CharP.cast_eq_zero_iff (ZMod m) m _).mp
        (bins j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
    by_cases pp : IsPrimePow d
    · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow pp] at divides
      have prime := Nat.minFac_prime (by omega : d ≠ 1)
      have same := ((Nat.dvd_prime prime).mp divides).resolve_left (by omega)
      obtain ⟨r, _, _, hr⟩ := (isPrimePow_nat_iff_bounded_log_minFac d).mp pp
      exact ⟨same ▸ prime, r, by simpa [same] using hr⟩
    · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow hd pp] at divides
      exact False.elim ((by omega : m ≠ 1) (Nat.dvd_one.mp divides))
  · rintro ⟨prime, pow⟩ j hj hjd
    let : Fact m.Prime := ⟨prime⟩
    have support := (repunit_support_iff_primePower_arity m d (by omega) B eqn).mpr pow
    by_contra nz
    exact no_repunit_in_gap (by omega) (by omega : j+1 ≤ d) ((support _).mp nz)

/-- Exact support over any modulus m>1 and arity d>1. -/
theorem composite_support_iff (m d : ℕ) (hm : 1 < m) (hd : 1 < d)
    (B : PowerSeries (ZMod m)) (eqn : B = 1 + X * B^d) :
    (∀ n, coeff n B ≠ 0 ↔ ∃ k, n = repunitIndex d k) ↔
      m.Prime ∧ ∃ r : ℕ, d = m^r := by
  constructor
  · intro support
    apply (gap_iff_prime_power m d hm hd B eqn).mp
    intro j hj hjd
    by_contra nz
    exact no_repunit_in_gap (by omega) (by omega : j+1 ≤ d) ((support _).mp nz)
  · rintro ⟨prime, pow⟩
    let : Fact m.Prime := ⟨prime⟩
    exact (repunit_support_iff_primePower_arity m d (by omega) B eqn).mpr pow

theorem integral_composite_support_iff (m d : ℕ) (hm : 1 < m) (hd : 1 < d)
    (A E : PowerSeries ℤ) (eqn : A = 1 + X * A^d + m • E) :
    (∀ n, (¬ (m : ℤ) ∣ coeff n A) ↔ ∃ k, n = repunitIndex d k) ↔
      m.Prime ∧ ∃ r : ℕ, d = m^r := by
  have reduced := (integral_correction_iff m A _).mp ⟨E, eqn⟩
  have hB : reduceSeries m A = 1 + X * (reduceSeries m A)^d := by
    simpa only [reduceSeries, map_add, map_one, map_mul, PowerSeries.map_X, map_pow] using reduced
  simpa only [coeff_reduceSeries, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using
    composite_support_iff m d hm hd (reduceSeries m A) hB

#print axioms gap_successor
#print axioms gap_iff_prime_power
#print axioms integral_composite_support_iff
end GovernedDiscovery
