import FrobeniusOverRing
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sharp arity criterion

In characteristic p, for positive d, the normalized solution of
B = 1 + X B^d is supported exactly on the base-d repunits if and only
if d is a power of p. The first nonrepunit witness for the other arities
is given explicitly.
-/

namespace GeneralizedParity

open PowerSeries

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

private theorem pointed_coeff_succ (d : ℕ) (B : PowerSeries R)
    (eq : B = 1 + X * B ^ d) (n : ℕ) : coeff (n+1) B = coeff n (B ^ d) := by
  simpa only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
    coeff_succ_X_mul] using congrArg (coeff (n+1)) eq

/-- If d=p^r s then the coefficient at degree p^r+1 is s modulo p. -/
theorem mixed_arity_obstruction (r s : ℕ) (B : PowerSeries R)
    (eq : B = 1 + X * B ^ (p ^ r * s)) : coeff (p ^ r + 1) B = (s : R) := by
  have hC : constantCoeff B = 1 := by
    simpa only [map_add, map_one, map_mul, constantCoeff_X, zero_mul,
      add_zero] using congrArg constantCoeff eq
  have h1 : coeff 1 B = 1 := by
    simpa only [coeff_zero_eq_constantCoeff, map_pow, hC, one_pow] using
      pointed_coeff_succ _ B eq 0
  rw [pointed_coeff_succ _ B eq, Nat.mul_comm (p ^ r) s, pow_mul,
    primePower_coeff p r, if_pos (dvd_refl _),
    Nat.div_self (pow_pos (Fact.out : p.Prime).pos r), coeff_one_pow, h1, hC, one_pow,
    mul_one, mul_one]
  exact map_natCast (iterateFrobenius R p r) s

/-- The coefficients between degree one and the explicit obstruction vanish. -/
theorem mixed_arity_before_obstruction (r s : ℕ) (B : PowerSeries R)
    (eq : B = 1 + X * B ^ (p ^ r * s)) (j : ℕ) (hj : 0 < j) (hlt : j < p ^ r) :
    coeff (j+1) B = 0 := by
  rw [pointed_coeff_succ _ B eq, Nat.mul_comm (p ^ r) s, pow_mul, primePower_coeff p r]
  exact if_neg fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hj h)

/-- Between the first and second positive repunits, every index is absent. -/
private theorem repunit_gap {d n : ℕ} (hn : 1 < n) (hd : n ≤ d) :
    ¬ ∃ k, n = repunitIndex d k := by
  rintro ⟨k, eq⟩
  cases k with
  | zero => simp [repunitIndex] at eq; omega
  | succ k =>
    cases k with
    | zero => simp [repunitIndex] at eq; omega
    | succ k =>
      have pos : 0 < repunitIndex d (k+1) := by simp [repunitIndex]
      have lower := Nat.le_mul_of_pos_right d pos
      change n = d * repunitIndex d (k + 1) + 1 at eq
      omega

/-- For every positive arity, exact repunit support holds precisely at
prime-power arities, including the linear case d=1. -/
theorem repunit_support_iff_primePower_arity [Nontrivial R] (d : ℕ) (hd : d ≠ 0)
    (B : PowerSeries R) (eq : B = 1 + X * B ^ d) :
    (∀ n, coeff n B ≠ 0 ↔ ∃ k, n = repunitIndex d k) ↔ ∃ r, d = p ^ r := by
  constructor
  · intro support
    obtain ⟨r, s, coprime, split⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p
      (Fact.out : p.Prime).ne_one
    by_cases hs : s = 1
    · exact ⟨r, by simpa [hs] using split⟩
    · have hs0 : s ≠ 0 := fun hz => coprime (hz ▸ dvd_zero p)
      have large : 1 < s := by omega
      have qpos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
      have gap : p ^ r + 1 ≤ d := by
        rw [split]
        have strict : p ^ r < p ^ r * s := by
          simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left large qpos
        omega
      have witness := mixed_arity_obstruction p r s B (split ▸ eq)
      have nz : (s : R) ≠ 0 := fun z => coprime ((CharP.cast_eq_zero_iff R p s).1 z)
      exact False.elim ((repunit_gap (by omega : 1 < p ^ r + 1) gap)
        ((support _).1 (witness ▸ nz)))
  · rintro ⟨r, rfl⟩
    obtain ⟨h₀, hs⟩ := (ring_equation_iff_recurrence p r B).1 eq
    exact coeff_ne_zero_iff (pow_pos (Fact.out : p.Prime).pos r) (fun j => coeff j B) h₀ hs (one_ne_zero : (1 : R) ≠ 0)

/-- The sharp arity criterion for the actual divisibility of integer coefficients,
with a completely unrestricted correction series. -/
theorem integral_repunit_support_iff_primePower_arity (d : ℕ) (hd : d ≠ 0)
    (A E : PowerSeries ℤ) (eq : A = 1 + X * A ^ d + p • E) :
    (∀ n, (¬ (p : ℤ) ∣ coeff n A) ↔ ∃ k, n = repunitIndex d k) ↔ ∃ r, d = p ^ r := by
  have reduced := (integral_correction_iff p A _).1 ⟨E, eq⟩
  have hB : reduceSeries p A = 1 + X * (reduceSeries p A) ^ d := by
    simpa only [reduceSeries, map_add, map_one, map_mul, PowerSeries.map_X, map_pow] using reduced
  simpa only [coeff_reduceSeries, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using
    repunit_support_iff_primePower_arity p d hd (reduceSeries p A) hB

#print axioms integral_repunit_support_iff_primePower_arity
#print axioms mixed_arity_obstruction
#print axioms mixed_arity_before_obstruction
#print axioms repunit_support_iff_primePower_arity

end GeneralizedParity
