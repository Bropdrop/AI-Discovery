import FrobeniusOverRing
import Mathlib.Algebra.Ring.GeomSum

/-!
# Simultaneous coefficient and degree precision of Picard iteration

The arity is p^r*s; the coefficient ring may be any commutative ring. Starting
with one digit of p-adic agreement, every Picard step gains r digits and one
power of the multiplier X.
-/

namespace GovernedDiscovery.Picard

variable {R : Type*} [CommRing R]

def step (d : ℕ) (offset x u : R) : R := offset + x * u^d

def iterate (d : ℕ) (offset x seed : R) : ℕ → R
  | 0 => seed
  | t+1 => step d offset x (iterate d offset x seed t)

/-- Raising to a prime power p adds the factor p to any divisor of a difference
already divisible by p. The divisor may include unrelated factors. -/
private theorem prime_gain {p : ℕ} (hp : p.Prime) {u v g : R}
    (hg : (p : R) ∣ g) (hu : g ∣ u - v) : (p : R) * g ∣ u^p - v^p := by
  have square : (p : R) * g ∣ (u-v)^2 := by
    rw [pow_two]
    exact mul_dvd_mul (hg.trans hu) hu
  have high := square.trans (pow_dvd_pow (u-v) hp.two_le)
  have linear : (p : R) * g ∣ (p : R) * (u-v) := mul_dvd_mul_left _ hu
  simpa only [sub_add_cancel] using hp.dvd_add_pow_sub_pow_of_dvd (u-v) v high linear

theorem power_gain {p : ℕ} (hp : p.Prime) {u v g : R}
    (hg : (p : R) ∣ g) (hu : g ∣ u-v) (r s : ℕ) :
    (p : R)^r * g ∣ u^(p^r*s) - v^(p^r*s) := by
  have h (j : ℕ) : (p : R)^j * g ∣ u^(p^j) - v^(p^j) := by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      have next := prime_gain hp (hg.trans (dvd_mul_left _ _)) ih
      rw [pow_succ p j, pow_mul, pow_mul, pow_succ' (p : R), mul_assoc]
      exact next
  simpa only [pow_mul] using (h r).trans (sub_dvd_pow_sub_pow (u^(p^r)) (v^(p^r)) s)

/-- A Picard step simultaneously acquires the multiplier x and r digits, even
when the full arity has an additional factor s. -/
theorem step_gain {p : ℕ} (hp : p.Prime) (r s : ℕ) (offset x : R) {u v g : R}
    (hg : (p:R) ∣ g) (hu : g ∣ u-v) :
    (x*(p:R)^r)*g ∣ step (p^r*s) offset x u - step (p^r*s) offset x v := by
  have h := mul_dvd_mul_left x (power_gain hp hg hu r s)
  simpa only [step, add_sub_add_left_eq_sub, ← mul_sub, mul_assoc] using h

/-- Picard iteration propagates an initial mixed divisor g, as long as p divides g. -/
theorem iterate_gain {p : ℕ} (hp : p.Prime) (r s : ℕ) (offset x : R)
    {A B g : R} (fixed : step (p^r*s) offset x A = A)
    (hg : (p:R) ∣ g) (hB : g ∣ B-A) (t : ℕ) :
    (x*(p:R)^r)^t*g ∣ iterate (p^r*s) offset x B t - A := by
  induction t with
  | zero => simpa only [iterate, pow_zero, one_mul] using hB
  | succ t ih =>
    have h := step_gain hp r s offset x (hg.trans (dvd_mul_left _ _)) ih
    rw [fixed] at h
    simpa only [iterate, pow_succ', mul_assoc] using h

/-- Closed mixed-precision estimate for initial error divisible by p^k x^h. -/
theorem mixed_precision {p : ℕ} (hp : p.Prime) (r s k h t : ℕ) (hk : 0 < k)
    (offset x A B : R) (fixed : step (p^r*s) offset x A = A)
    (seed : (p:R)^k*x^h ∣ B-A) :
    (p:R)^(k+r*t)*x^(h+t) ∣ iterate (p^r*s) offset x B t-A := by
  have hg : (p:R) ∣ (p:R)^k*x^h := (dvd_pow_self (p:R) hk.ne').trans (dvd_mul_right _ _)
  have lift := iterate_gain hp r s offset x fixed hg seed t
  convert lift using 1
  rw [pow_add, pow_add, pow_mul, mul_pow]
  ring

open PowerSeries GeneralizedParity

/-- The 0/1 repunit seed starts the exact integer solution to precision one. -/
theorem repunit_seed {p : ℕ} [Fact p.Prime] (r : ℕ) (A E : PowerSeries ℤ)
    (eq : A = 1 + X*A^(p^r)+p • E) :
    (p : PowerSeries ℤ) ∣ repunitLift (p^r)-A := by
  have values := (integral_primePower_iff_residues p r A).1 ⟨E,eq⟩
  have same : reduceSeries p A = reduceSeries p (repunitLift (p^r)) := by
    classical
    apply PowerSeries.ext
    intro n
    by_cases inside : ∃ k, n=repunitIndex (p^r) k
    · simpa [repunitLift, inside] using (values n).1 inside
    · simpa [repunitLift, inside] using (values n).2 inside
  obtain ⟨Q, hQ⟩ := (integral_correction_iff p A _).2 same
  refine ⟨-Q, ?_⟩
  rw [hQ,nsmul_eq_mul]
  ring

/-- A finite number of Picard substitutions into the canonical repunit seed
computes the ENTIRE integer series modulo p^(1+r*t), with additional exact
agreement below degree t. -/
theorem repunit_picard_precision {p : ℕ} [Fact p.Prime] (r t : ℕ) (A E : PowerSeries ℤ)
    (eq : A = 1 + X*A^(p^r)+p • E) :
    (p:PowerSeries ℤ)^(1+r*t)*X^t ∣
      iterate (p^r) (1+p • E) X (repunitLift (p^r)) t-A := by
  have fixed : step (p^r*1) (1+p • E) X A = A := by
    simpa only [step, mul_one, add_right_comm] using eq.symm
  have seed : (p:PowerSeries ℤ)^1*X^0 ∣ repunitLift (p^r)-A := by
    simpa only [pow_one, pow_zero, mul_one] using repunit_seed r A E eq
  simpa only [mul_one, zero_add] using mixed_precision (Fact.out : p.Prime)
    r 1 1 0 t (by decide) _ X A _ fixed seed

#print axioms power_gain
#print axioms mixed_precision
#print axioms repunit_picard_precision

end GovernedDiscovery.Picard
