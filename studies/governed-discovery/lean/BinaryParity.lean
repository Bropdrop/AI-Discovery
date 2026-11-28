import PointedCoefficients

/-!
# The binary Frobenius identity and coefficientwise converse

Formal series over the integers are sequences of coefficients. The Cauchy
square has the usual finite antidiagonal sum. Its middle term survives
modulo two exactly in even degree. The proof of this cancellation adapts
the previously verified Bropdrop proof for OEIS A368635.
-/

namespace GeneralizedParity

/-- Starting at index s, take the Cauchy square of the shifted sequence. -/
def squareCoeff (a : Nat → Int) (s n : Nat) : Int :=
  ((List.range (n+1)).map fun i => a (s+i) * a (s+(n-i))).sum

private theorem peel (a : Nat → Int) (s n : Nat) :
    squareCoeff a s (n + 2) =
      2 * (a s * a (s + (n + 2))) + squareCoeff a (s + 1) n := by
  unfold squareCoeff
  rw [List.range_succ, List.map_append, List.sum_append_int, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
    List.map_nil, List.sum_nil, Int.add_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_self]
  have middle : ((List.range (n + 1)).map (fun i =>
      a (s + (i + 1)) * a (s + (n + 2 - (i + 1))))).sum =
      ((List.range (n + 1)).map (fun i =>
      a (s + 1 + i) * a (s + 1 + (n - i)))).sum := by
    congr 1
    apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    congr 2 <;> omega
  rw [middle, Int.mul_comm (a (s + (n + 2))) (a s)]
  omega

private theorem square_mod_two (z : Int) : (z * z) % 2 = z % 2 := by
  rw [Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem square_even (a : Nat → Int) (m s : Nat) :
    squareCoeff a s (2 * m) % 2 = a (s + m) % 2 := by
  induction m generalizing s with
  | zero => simp [squareCoeff, List.range_succ, square_mod_two]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, peel]
    have h := ih (s + 1)
    rw [show s + 1 + m = s + (m + 1) by omega] at h
    omega

theorem square_odd (a : Nat → Int) (m s : Nat) :
    squareCoeff a s (2 * m + 1) % 2 = 0 := by
  induction m generalizing s with
  | zero =>
    simp [squareCoeff, List.range_succ, Int.mul_comm (a (s + 1)) (a s)]
    omega
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, peel]
    have h := ih (s + 1)
    omega


/-- Coefficient form of Frobenius for an arbitrary integer series reduced mod two. -/
theorem binary_frobenius (a : Nat → Int) (n : Nat) :
    squareCoeff a 0 n % 2 = if 2 ∣ n then a (n / 2) % 2 else 0 := by
  by_cases h : 2 ∣ n

  · rw [if_pos h]
    obtain ⟨m, rfl⟩ := h
    simpa using square_even a m 0
  · have e : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg h]
    exact (congrArg (fun t => squareCoeff a 0 t % 2) e).trans (square_odd a (n / 2) 0)


/-- The integer fixed-point equation modulo two forces the complete parity pattern. -/
theorem parity_of_square (a : Nat → Int) (initial : a 0 % 2 = 1)
    (step : ∀ n, a (n+1) % 2 = squareCoeff a 0 n % 2) (n : Nat) :
    a n % 2 = 1 ↔ ∃ k : Nat, n+1 = 2^k := by
  exact coeff_one_iff_binary (fun j => a j % 2) initial
    (fun j => (step j).trans (binary_frobenius a j)) (by decide) n

private theorem at_successor (n : Nat) :
    (∃ k, n+1+1=2^k) ↔ 2 ∣ n ∧ ∃ k, n/2+1=2^k := by
  constructor
  · rintro ⟨k,h⟩
    cases k with
    | zero => simp at h
    | succ k =>
      rw [Nat.pow_succ] at h
      exact ⟨by omega, k, by omega⟩
  · rintro ⟨d,k,h⟩
    exact ⟨k+1, by rw [Nat.pow_succ, ← h]; omega⟩

/-- Necessary and sufficient conditions, expressed entirely in the original
integer coefficients. The backward implication reconstructs the whole
fixed-point equation modulo two, including its constant term. -/
theorem parity_iff_reduced_square (a : Nat → Int) :
    (∀ n, a n % 2 = 1 ↔ ∃ k : Nat, n+1=2^k) ↔
    (a 0 % 2 = 1 ∧ ∀ n, a (n+1) % 2 = squareCoeff a 0 n % 2) := by
  constructor
  · intro pat
    refine ⟨(pat 0).2 ⟨0,rfl⟩, ?_⟩
    intro n
    rw [binary_frobenius]
    have h := (pat (n+1)).trans (at_successor n)
    by_cases d : 2 ∣ n
    · rw [if_pos d]
      have e : a (n+1)%2=1 ↔ a (n/2)%2=1 := by
        simpa [d, ← pat (n/2)] using h
      omega
    · rw [if_neg d]
      have e : ¬ a (n+1)%2=1 := fun yes => d (h.mp yes).1
      omega
  · rintro ⟨initial, step⟩
    exact parity_of_square a initial step

#print axioms binary_frobenius
#print axioms parity_iff_reduced_square

end GeneralizedParity
