import SupportAndValues

/-! Equal support and different pointed solutions in a four-element ring of characteristic two. -/

namespace GovernedDiscovery.SupportAndValues

open PowerSeries

abbrev BinaryProduct := ZMod 2 × ZMod 2

def leftIdempotent : BinaryProduct := (1, 0)
def rightIdempotent : BinaryProduct := (0, 1)

theorem binary_product_char_two : (2 : BinaryProduct) = 0 := by decide

private theorem left_power (n : ℕ) : leftIdempotent ^ (n+1) = leftIdempotent := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    decide

private theorem right_power (n : ℕ) : rightIdempotent ^ (n+1) = rightIdempotent := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    decide

/-- The two normalized geometric solutions disagree at every degree after the linear term. -/
theorem binary_product_tail (n : ℕ) :
    coeff (n+2) (geometric leftIdempotent) = (1, 0) ∧
    coeff (n+2) (geometric rightIdempotent) = (0, 1) := by
  rw [coeff_geometric_succ, coeff_geometric_succ, left_power, right_power]
  exact ⟨rfl, rfl⟩

/-- Both characteristic-two solutions have full positive support and different multipliers. -/
theorem binary_product_counterexample :
    coefficientSupport (geometric leftIdempotent) = {n | 0 < n} ∧
    coefficientSupport (geometric rightIdempotent) = {n | 0 < n} ∧
    geometric leftIdempotent ≠ geometric rightIdempotent ∧
    multiplier leftIdempotent ≠ multiplier rightIdempotent := by
  have hs (a : BinaryProduct) (h : a ≠ 0) (power : ∀ n : ℕ, a ^ (n+1) = a) :
      coefficientSupport (geometric a) = {n | 0 < n} := by
    ext n
    cases n with
    | zero => simp [coefficientSupport]
    | succ n =>
      cases n with
      | zero => simp [coefficientSupport]
      | succ n => simp [coefficientSupport, power, h]
  have distinct : leftIdempotent ≠ rightIdempotent := by decide
  exact ⟨hs leftIdempotent (by decide) left_power, hs rightIdempotent (by decide) right_power,
    fun h => distinct (geometric_injective h), fun h => distinct (multiplier_injective h)⟩

#print axioms binary_product_char_two
#print axioms binary_product_tail
#print axioms binary_product_counterexample

end GovernedDiscovery.SupportAndValues
