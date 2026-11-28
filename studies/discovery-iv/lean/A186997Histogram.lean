import A186997Resolution

/-! Exact dyadic histograms for the binary orders of OEIS A186997.
The source power series and Bala's coefficient formulas come from A186997Resolution.
-/

namespace GovernedDiscovery.A186997.Histogram

open GovernedDiscovery.Hanna PowerSeries

/-- The binary valuation of the coefficient at the requested index. -/
noncomputable def orderAt (A : PowerSeries ℤ) (n : ℕ) : ℕ :=
  v₂ (coeff n A).natAbs

/-- The high bit of a binary block contributes exactly one to its digit sum. -/
theorem ones_high_bit (m j : ℕ) (hj : j < 2 ^ m) :
    ones (2 ^ m + j) = ones j + 1 := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    decide
  | succ m ih =>
    have low : j / 2 < 2 ^ m := by rw [pow_succ] at hj; omega
    have smaller := ih (j / 2) low
    rw [pow_succ']
    rcases Nat.mod_two_eq_zero_or_one j with even | odd
    · have h₁ : 2 * 2 ^ m + j = 2 * (2 ^ m + j / 2) := by omega
      have h₂ : j = 2 * (j / 2) := by omega
      rw [h₁, ones_double, smaller]
      conv_rhs => rw [h₂, ones_double] 

    · have h₁ : 2 * 2 ^ m + j = 2 * (2 ^ m + j / 2) + 1 := by omega
      have h₂ : j = 2 * (j / 2) + 1 := by omega
      rw [h₁, ones_double_plus_one, smaller]
      conv_rhs => rw [h₂, ones_double_plus_one]

/-- Number of arguments below len whose value is r. -/
def tally (f : ℕ → ℕ) (len r : ℕ) : ℕ :=
  ((Finset.range len).filter (fun j => f j = r)).card

private theorem tally_sum (f : ℕ → ℕ) (len r : ℕ) :
    tally f len r = ∑ j ∈ Finset.range len, (if f j = r then 1 else 0) :=
  Finset.card_filter _ _

private theorem tally_congr {f g : ℕ → ℕ} {len r s : ℕ}
    (h : ∀ j < len, f j = r ↔ g j = s) : tally f len r = tally g len s := by
  unfold tally
  congr 1
  exact Finset.filter_congr fun j hj => h j (Finset.mem_range.mp hj)

/-- The popcounts of all binary words of length m have binomial multiplicities. -/
theorem popcount_histogram (m r : ℕ) : tally ones (2 ^ m) r = m.choose r := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r => simp [tally, ones, Nat.choose]
  | succ m ih =>
    have split (s : ℕ) : tally ones (2 ^ (m+1)) s =
        tally ones (2 ^ m) s + tally (fun j => ones j + 1) (2 ^ m) s := by
      simp only [tally_sum]
      rw [show 2 ^ (m+1) = 2 ^ m + 2 ^ m by rw [pow_succ]; omega, Finset.sum_range_add]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [ones_high_bit m j (Finset.mem_range.mp hj)]
    cases r with
    | zero =>
      rw [split, ih]
      simp [tally]
    | succ r =>
      rw [split, ih]
      have shift : tally (fun j => ones j + 1) (2 ^ m) (r+1) = tally ones (2 ^ m) r :=
        tally_congr fun j _ => by simp
      rw [shift, ih, Nat.choose_succ_succ, Nat.add_comm]

/-- Bala's odd-index formula with the Catalan valuation evaluated. -/
theorem odd_order (A : PowerSeries ℤ) (source : A = 1 + X*A^3 + X^2*A^4)
    (h : ℕ) (positive : 0 < h) : orderAt A (2*h-1) + 1 = ones h := by
  have odd := (odd_index_bala A source (h-1)).2
  rw [show 2*(h-1)+1 = 2*h-1 by omega] at odd
  have cat := cat_val (h-1)
  rw [show h-1+1 = h by omega] at cat
  simpa [orderAt, odd] using cat

/-- The even-index formula includes the exceptional initial coefficient at index 2. -/
theorem even_order (A : PowerSeries ℤ) (source : A = 1 + X*A^3 + X^2*A^4)
    (j : ℕ) : orderAt A (2*(j+1)) = 2 + ones j := by
  rw [series_unique A source]
  have h := odd_degree_valuation (j+1) (by omega)
  rw [coeff_succ_X_mul] at h
  simpa [orderAt] using h

/-- The order at each positive odd index rises by three at the even index three places later. -/
theorem paired_orders (A : PowerSeries ℤ) (source : A = 1 + X*A^3 + X^2*A^4)
    (h : ℕ) (positive : 0 < h) : orderAt A (2*(h+1)) = orderAt A (2*h-1) + 3 := by
  have odd := odd_order A source h positive
  have even := even_order A source h
  omega

/-- Pointwise orders for the paired odd and even dyadic blocks. -/
theorem block_orders (A : PowerSeries ℤ) (source : A = 1 + X*A^3 + X^2*A^4)
    (m j : ℕ) (hj : j < 2 ^ m) :
    orderAt A (2*(2^m+j)-1) = ones j ∧
    orderAt A (2*(2^m+j+1)) = ones j+3 := by
  have high := ones_high_bit m j hj
  have positive : 0 < 2^m+j := by have := Nat.two_pow_pos m; omega
  have odd := odd_order A source (2^m+j) positive
  have even := paired_orders A source (2^m+j) positive
  omega

/-- Each order r in the odd block and r+3 in its even partner occurs choose(m,r) times. -/
theorem paired_histogram (A : PowerSeries ℤ) (source : A = 1 + X*A^3 + X^2*A^4)
    (m r : ℕ) :
    tally (fun j => orderAt A (2*(2^m+j)-1)) (2^m) r = m.choose r ∧
    tally (fun j => orderAt A (2*(2^m+j+1))) (2^m) (r+3) = m.choose r := by
  constructor
  · rw [← popcount_histogram m r]
    exact tally_congr fun j hj => by rw [(block_orders A source m j hj).1]
  · rw [← popcount_histogram m r]
    exact tally_congr fun j hj => by simp [(block_orders A source m j hj).2]

/-- The first 2^m strictly positive even indices have the same histogram shifted by two. -/
theorem even_prefix_histogram (A : PowerSeries ℤ) (source : A = 1 + X*A^3 + X^2*A^4)
    (m r : ℕ) :
    tally (fun j => orderAt A (2*(j+1))) (2^m) (r+2) = m.choose r := by
  rw [← popcount_histogram m r]
  exact tally_congr fun j _ => by have := even_order A source j; omega

#print axioms ones_high_bit
#print axioms popcount_histogram
#print axioms paired_orders
#print axioms block_orders
#print axioms paired_histogram
#print axioms even_prefix_histogram

end GovernedDiscovery.A186997.Histogram
