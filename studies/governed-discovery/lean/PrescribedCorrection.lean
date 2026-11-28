import Mathlib.RingTheory.PowerSeries.Basic

namespace GeneralizedParity

open PowerSeries

variable {R : Type*} [CommSemiring R]

/-- The first n+1 coefficients determine degree n of every Cauchy power. -/
private theorem power_coefficient_local (p n : ℕ) (A B : PowerSeries R)
    (h : ∀ j ≤ n, coeff j A = coeff j B) : coeff n (A ^ p) = coeff n (B ^ p) := by
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.prod_congr rfl
  intro i hi
  apply h
  rw [← (Finset.mem_finsuppAntidiag.mp hv).1]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) hi

private theorem prescribed_equation_iff (p : ℕ) (A E : PowerSeries R) :
    (A = 1 + X * A ^ p + E) ↔
      coeff 0 A = 1 + coeff 0 E ∧
        ∀ n : ℕ, coeff (n+1) A = coeff n (A ^ p) + coeff (n+1) E := by
  constructor
  · intro h
    constructor
    · simpa only [map_add, coeff_zero_one, coeff_zero_X_mul,
        add_zero] using congrArg (coeff 0) h
    · intro n
      simpa only [map_add, coeff_one, Nat.succ_ne_zero,
        if_false, coeff_succ_X_mul, zero_add] using congrArg (coeff (n+1)) h
  · rintro ⟨h₀, hs⟩
    apply PowerSeries.ext
    rintro (_ | n)
    · simpa only [map_add, coeff_zero_one, coeff_zero_X_mul,
        add_zero] using h₀
    · simpa only [map_add, coeff_one, Nat.succ_ne_zero,
        if_false, coeff_succ_X_mul, zero_add] using hs n

/-- Given correction coefficients, the next coefficient can use zero placeholders
above degree n because degree n of a power only sees coefficients through n. -/
private noncomputable def coefficientWithCorrection (p : ℕ) (E : PowerSeries R) : ℕ → R
  | 0 => 1 + coeff 0 E
  | n + 1 => coeff n ((PowerSeries.mk (fun j =>
      if _h : j < n + 1 then coefficientWithCorrection p E j else 0)) ^ p)
      + coeff (n+1) E
termination_by n => n

/-- Every prescribed offset gives exactly one formal solution for every natural arity. -/
theorem existsUnique_with_offset (p : ℕ) (E : PowerSeries R) :
    ∃! A : PowerSeries R, A = 1 + X * A ^ p + E := by
  let C : PowerSeries R := PowerSeries.mk (coefficientWithCorrection p E)
  have initial : coeff 0 C = 1 + coeff 0 E := by
    change coeff 0 (PowerSeries.mk _) = _
    rw [coeff_mk, coefficientWithCorrection]
  have step (n : ℕ) :
      coeff (n+1) C = coeff n (C ^ p) + coeff (n+1) E := by
    change coeff (n+1) (PowerSeries.mk _) = _
    rw [coeff_mk, coefficientWithCorrection]
    apply congrArg (· + coeff (n+1) E)
    apply power_coefficient_local
    intro j hj
    simp only [C, coeff_mk, dif_pos (Nat.lt_succ_of_le hj)]
  refine ⟨C, (prescribed_equation_iff p C E).2 ⟨initial, step⟩, ?_⟩
  intro A hA
  obtain ⟨h₀, hs⟩ := (prescribed_equation_iff p A E).1 hA
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h₀.trans initial.symm
    | succ n =>
      rw [hs, step]
      apply congrArg (· + coeff (n+1) E)
      exact power_coefficient_local p n A C fun j hj => ih j (Nat.lt_succ_of_le hj)

/-- The correction modulus and the arity can be chosen independently. -/
theorem existsUnique_prescribed_correction (arity modulus : ℕ) (E : PowerSeries R) :
    ∃! A : PowerSeries R, A = 1 + X * A ^ arity + modulus • E :=
  existsUnique_with_offset arity (modulus • E)

#print axioms existsUnique_prescribed_correction

end GeneralizedParity
