import Mathlib.Data.Nat.Choose.Factorization

/-!
# Exact divisibility of a finite sum with a unique minimal summand

The underlying divisibility argument works over every commutative ring and
requires no primality. Over the integers it yields the usual prime-adic
valuation of a finite sum, with zero summands allowed in the remainder.
-/

namespace GovernedDiscovery.UniqueMinimum

/-- If exactly one summand has order exactly `v` and all other summands
are divisible by the next power, then the sum has order exactly `v`.
Zero summands are allowed. Neither primality nor a domain is required. -/
theorem finite_sum_exact_dvd {R ι : Type*} [CommRing R] (p : R) (v : ℕ)
    (s : Finset ι) (f : ι → R) {i : ι} (hi : i ∈ s)
    (hlo : p ^ v ∣ f i) (hhi : ¬ p ^ (v + 1) ∣ f i)
    (hrest : ∀ j ∈ s, j ≠ i → p ^ (v + 1) ∣ f j) :
    p ^ v ∣ ∑ j ∈ s, f j ∧ ¬ p ^ (v + 1) ∣ ∑ j ∈ s, f j := by
  classical
  have hr : p ^ (v + 1) ∣ ∑ j ∈ s.erase i, f j := Finset.dvd_sum fun j hj =>
    hrest j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  rw [← Finset.sum_erase_add s f hi]
  refine ⟨dvd_add (dvd_trans (pow_dvd_pow p (Nat.le_succ v)) hr) hlo, ?_⟩
  intro h
  apply hhi
  simpa using dvd_sub h hr

/-- All terms have order at least `v`. Cancellation at the next power forces
a second term of order exactly `v` whenever there is a first such term. -/
theorem cancellation_requires_second {R ι : Type*} [CommRing R] (p : R) (v : ℕ)
    (s : Finset ι) (f : ι → R) {i : ι} (hi : i ∈ s)
    (hbase : ∀ j ∈ s, p ^ v ∣ f j) (hfirst : ¬ p ^ (v + 1) ∣ f i)
    (hsum : p ^ (v + 1) ∣ ∑ j ∈ s, f j) :
    ∃ j ∈ s, j ≠ i ∧ p ^ v ∣ f j ∧ ¬ p ^ (v + 1) ∣ f j := by
  classical
  by_contra! h
  exact (finite_sum_exact_dvd p v s f hi (hbase i hi) hfirst
    (fun j hj hji => h j hj hji (hbase j hj))).2 hsum

/-- Positive and negative integers have the same prime order as their
absolute value. The nonzero condition is essential to this equivalence. -/
theorem pow_dvd_iff_order {p : ℕ} (hp : p.Prime) (z : ℤ) (hz : z ≠ 0) (k : ℕ) :
    (p : ℤ) ^ k ∣ z ↔ k ≤ z.natAbs.factorization p := by
  have hn : z.natAbs ≠ 0 := fun h => hz (Int.natAbs_eq_zero.mp h)
  rw [← hp.pow_dvd_iff_le_factorization hn, ← Int.natCast_dvd]
  simp

/-- A finite sum of signed integers with a unique nonzero term of smallest
prime order is nonzero and has precisely that order. The sum may
contain additional zero terms since factorization at zero is conventionally
zero in Mathlib. -/
theorem prime_order_sum {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℤ) {i : ι} (hi : i ∈ s) (hne : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → f j ≠ 0 →
      (f i).natAbs.factorization p < (f j).natAbs.factorization p) :
    (∑ j ∈ s, f j) ≠ 0 ∧
      (∑ j ∈ s, f j).natAbs.factorization p = (f i).natAbs.factorization p := by
  let v := (f i).natAbs.factorization p
  have hlo : (p : ℤ)^v ∣ f i := (pow_dvd_iff_order hp _ hne _).2 le_rfl
  have hhi : ¬ (p : ℤ)^(v+1) ∣ f i := fun h =>
    Nat.not_succ_le_self v ((pow_dvd_iff_order hp _ hne _).1 h)
  have hr (j : ι) (hj : j ∈ s) (hji : j ≠ i) : (p : ℤ)^(v+1) ∣ f j := by
    by_cases hz : f j = 0
    · rw [hz]
      exact dvd_zero _
    · exact (pow_dvd_iff_order hp _ hz _).2 (hmin j hj hji hz)
  obtain ⟨hl, hh⟩ := finite_sum_exact_dvd (p : ℤ) v s f hi hlo hhi hr
  have hs : (∑ j ∈ s, f j) ≠ 0 := fun h => hh (h ▸ dvd_zero _)
  apply And.intro hs
  apply Nat.le_antisymm _ ((pow_dvd_iff_order hp _ hs _).1 hl)
  exact Nat.le_of_not_gt fun h => hh ((pow_dvd_iff_order hp _ hs _).2 h)

#print axioms finite_sum_exact_dvd
#print axioms cancellation_requires_second
#print axioms pow_dvd_iff_order
#print axioms prime_order_sum

end GovernedDiscovery.UniqueMinimum
