import PrimeFrobenius
import TwistedCoefficients

/-!
# The pointed prime-power equation over characteristic-p commutative rings

Write q = p^r. The coefficient Frobenius need not be the identity. For
arbitrary initial c its iterates determine the coefficient at every repunit.
For c = 1 those coefficients are always one.
-/

namespace GeneralizedParity

open PowerSeries

variable {R : Type*} [CommRing R] (p r : ℕ) [Fact p.Prime] [CharP R p]

/-- The iterated coefficient Frobenius accompanies substitution of X^(p^r). -/
theorem primePower_eq_map_expand (B : PowerSeries R) :
    B ^ (p ^ r) = PowerSeries.map (iterateFrobenius R p r)
      (PowerSeries.expand (p ^ r) (pow_ne_zero r (Fact.out : p.Prime).ne_zero) B) :=
  (MvPowerSeries.map_iterateFrobenius_expand (σ := Unit) (R := R)
    p (Fact.out : p.Prime).ne_zero B r).symm

theorem primePower_coeff (B : PowerSeries R) (n : ℕ) :
    coeff n (B ^ (p ^ r)) = if p ^ r ∣ n then (coeff (n / p ^ r) B) ^ (p ^ r) else 0 := by
  rw [primePower_eq_map_expand p r, coeff_map, PowerSeries.coeff_expand]
  by_cases h : p ^ r ∣ n
  · simp [h, iterateFrobenius_def]
  · simp [h]

/-- The fixed-point equation with arbitrary initial coefficient gives a
Frobenius-twisted recurrence, including over rings with nilpotent elements. -/
theorem ring_equation_iff_twisted (c : R) (B : PowerSeries R) :
    (B = C c + X * B ^ (p ^ r)) ↔
      coeff 0 B = c ∧ ∀ n : ℕ, coeff (n+1) B =
        if p ^ r ∣ n then (coeff (n / p ^ r) B) ^ (p ^ r) else 0 := by
  constructor
  · intro h
    constructor
    · simpa only [map_add, coeff_zero_C, coeff_zero_X_mul, add_zero] using
        congrArg (coeff 0) h
    · intro n
      simpa only [map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul, primePower_coeff p r] using congrArg (coeff (n+1)) h
  · rintro ⟨h₀, hs⟩
    apply PowerSeries.ext
    rintro (_ | n)
    · simpa only [map_add, coeff_zero_C, coeff_zero_X_mul, add_zero] using h₀
    · simpa only [map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add,
        coeff_succ_X_mul, primePower_coeff p r] using hs n

/-- At the k-th base-q repunit the coefficient is c^(q^k); every
coefficient away from those indices vanishes. -/
theorem ring_equation_orbit (c : R) (B : PowerSeries R)
    (h : B = C c + X * B ^ (p ^ r)) :
    (∀ k, coeff (repunitIndex (p ^ r) k) B = c ^ ((p ^ r) ^ k)) ∧
      ∀ n, (¬ ∃ k, n = repunitIndex (p ^ r) k) → coeff n B = 0 := by
  let q := p ^ r
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨h₀, step⟩ := (ring_equation_iff_twisted p r c B).1 h
  let b (n : ℕ) := coeff n B
  have orbit (k : ℕ) : iterateCoefficient (fun x : R => x^q) c k = c ^ (q^k) := by
    induction k with
    | zero => simp [iterateCoefficient]
    | succ k ih => rw [iterateCoefficient, ih, ← pow_mul, pow_succ q]
  constructor
  · intro k
    exact (twisted_orbit_at hq b (fun x => x^q) step k).trans
      (by change iterateCoefficient _ (coeff 0 B) k = c ^ (q ^ k); rw [h₀, orbit])
  · exact twisted_zero_off hq b (fun x => x^q) (zero_pow hq.ne') step

/-- For constant one the Frobenius twist disappears on every coefficient of a
solution. -/
theorem ring_equation_iff_recurrence (B : PowerSeries R) :
    (B = 1 + X * B ^ (p ^ r)) ↔ coeff 0 B = 1 ∧
      ∀ n : ℕ, coeff (n+1) B = if p ^ r ∣ n then coeff (n / p ^ r) B else 0 := by
  have equation := ring_equation_iff_twisted p r (1 : R) B
  simp only [map_one] at equation
  rw [equation]
  apply and_congr_right
  intro initial
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  exact twisted_step_iff hq (fun n => coeff n B) initial
    (fun x => x ^ (p ^ r)) (zero_pow hq.ne') (one_pow _)

/-- Classification with converse over any commutative ring of characteristic p. -/
theorem ring_equation_iff_residues (B : PowerSeries R) :
    (B = 1 + X * B ^ (p ^ r)) ↔ ∀ n : ℕ,
      ((∃ k, n = repunitIndex (p ^ r) k) → coeff n B = 1) ∧
      ((¬ ∃ k, n = repunitIndex (p ^ r) k) → coeff n B = 0) := by
  rw [ring_equation_iff_recurrence p r]
  let b (n : ℕ) := coeff n B
  have hq : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos _
  exact ⟨fun ⟨h₀, hs⟩ => coeff_values hq b h₀ hs, recurrence_of_coeff_values hq b⟩

/-- For r>0 the power-of-q test characterizes the support in any nontrivial ring. -/
theorem ring_support_iff_power [Nontrivial R] (hr : r ≠ 0) (B : PowerSeries R)
    (h : B = 1 + X * B ^ (p ^ r)) (n : ℕ) :
    coeff n B ≠ 0 ↔ ∃ k, (p ^ r - 1)*n+1 = (p ^ r)^k := by
  obtain ⟨h₀, hs⟩ := (ring_equation_iff_recurrence p r B).1 h
  exact (coeff_ne_zero_iff (pow_pos (Fact.out : p.Prime).pos r) (fun j => coeff j B) h₀ hs (one_ne_zero : (1 : R) ≠ 0) n).trans
    (index_iff_power (Nat.one_lt_pow hr (Fact.out : p.Prime).one_lt) n)

/-- For integer lifts the modulus is p while the arity and repunit base are p^r. -/
theorem integral_primePower_iff_residues (A : PowerSeries ℤ) :
    (∃ E : PowerSeries ℤ, A = 1 + X * A ^ (p ^ r) + p • E) ↔
      ∀ n : ℕ, ((∃ k, n = repunitIndex (p ^ r) k) → ((coeff n A : ℤ) : ZMod p) = 1) ∧
        ((¬ ∃ k, n = repunitIndex (p ^ r) k) → ((coeff n A : ℤ) : ZMod p) = 0) := by
  rw [integral_correction_iff]
  simpa only [reduceSeries, map_add, map_one, map_mul, PowerSeries.map_X, map_pow,
    PowerSeries.coeff_map, Int.coe_castRingHom] using
    (ring_equation_iff_residues p r (reduceSeries p A))

#print axioms primePower_eq_map_expand
#print axioms ring_equation_orbit
#print axioms ring_equation_iff_residues
#print axioms ring_support_iff_power
#print axioms integral_primePower_iff_residues

end GeneralizedParity
