import OEISFamily

/-!
Exact bridge to the three definitions in Bropdrop's original A368635 statement.
The definitions below are copied verbatim from the earlier statement; the
coefficient-step lemmas come from the earlier proof. Only these definitions
and lemmas are needed to identify the original sequence with the new family.
-/
namespace OMA.S_oeis_a368635

/-- Cauchy product on indices from `s` through `s+n`; at s = 0 this is
the coefficient of x^n in the square of the generating function. -/
def squareCoeff (a : Nat → Int) (s n : Nat) : Int :=
  ((List.range (n + 1)).map fun i => a (s + i) * a (s + (n - i))).sum

/-- The coefficient of x^(n+1) on the right of the generating function equation. -/
def next (a : Nat → Int) (n : Nat) : Int :=
  3 * squareCoeff a 0 n - 2 * squareCoeff (fun i => (-1 : Int) ^ i * a i) 0 n

/-- The sequence, constructed recursively. Computing the next coefficient
uses only the preceding coefficients, up to and including index n. -/
def coeff : Nat → Int
  | 0 => 1
  | n + 1 => next (fun i => if _h : i ≤ n then coeff i else 0) n
termination_by n => n
decreasing_by omega

private theorem coeff_congr (a b : Nat → Int) (n : Nat)
    (h : ∀ i, i ≤ n → a i = b i) : squareCoeff a 0 n = squareCoeff b 0 n := by
  unfold squareCoeff
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  simp only [Nat.zero_add]
  rw [h i (by omega), h (n - i) (by omega)]

private theorem next_congr (a b : Nat → Int) (n : Nat)
    (h : ∀ i, i ≤ n → a i = b i) : next a n = next b n := by
  unfold next
  rw [coeff_congr a b n h, coeff_congr (fun i => (-1 : Int) ^ i * a i)
    (fun i => (-1 : Int) ^ i * b i) n (fun i hi => by rw [h i hi])]

private theorem coeff_step (n : Nat) : coeff (n + 1) = next coeff n := by
  rw [coeff]
  apply next_congr
  intro i hi
  simp [hi]


theorem original_eq_family : coeff = GeneralizedParity.a368635 := by
  apply (GeneralizedParity.a368635_iff coeff).mp
  exact ⟨by rw [coeff], coeff_step⟩

theorem original_parity_from_general (n : Nat) :
    coeff n % 2 = 1 ↔ ∃ k : Nat, n+1=2^k := by
  rw [original_eq_family]
  exact GeneralizedParity.family_parity 5 n

#print axioms original_eq_family
#print axioms original_parity_from_general

end OMA.S_oeis_a368635
