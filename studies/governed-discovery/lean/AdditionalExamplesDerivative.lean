import BinaryParity

/-!
# OEIS A397588

Paul D. Hanna's series starts at degree one and satisfies A = X + (X A²)'.
Seiichi Manyama recorded the resulting integer recurrence on July 3, 2026.
Wentao Li had already formalized the parity result. This construction starts
from the derivative equation and also proves existence and uniqueness.

https://oeis.org/A397588
https://github.com/VictorLiwentao/lean-oeis-proofs/blob/0a23974e54b90afd1453ef02c27cf8f617bad940/LeanOeisProofs/NewFormalization/A397588.lean#L211
-/

namespace GeneralizedParity.A397588

/-- Coefficients of the indeterminate X. -/
def indeterminate (n : Nat) : Int := if n = 1 then 1 else 0

/-- Multiplication of a series by X. -/
def timesX (s : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => s n

/-- The coefficient at degree n of the formal derivative. -/
def derivative (s : Nat → Int) (n : Nat) : Int := ((n+1 : Nat) : Int) * s (n+1)

/-- Hanna's generating-function equation, with constant coefficient zero as specified
by the OEIS generating series whose summation starts at one. -/
def SourceEquation (a : Nat → Int) : Prop :=
  a 0 = 0 ∧ ∀ n, a n = indeterminate n + derivative (timesX (squareCoeff a 0)) n

private theorem square_agrees {a b : Nat → Int} (n : Nat) (ha : a 0 = 0)
    (hb : b 0 = 0) (agree : ∀ i ≤ n, a i = b i) :
    squareCoeff a 0 (n+1) = squareCoeff b 0 (n+1) := by
  unfold squareCoeff
  congr 1
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  simp only [Nat.zero_add]
  by_cases left : i = 0
  · simp [left, ha, hb]
  by_cases right : i = n+1
  · simp [right, ha, hb]
  rw [agree i (by omega), agree (n+1-i) (by omega)]

/-- Integer coefficients constructed from prior terms. In degree n+1 the two
endpoint summands in the Cauchy square vanish because the constant term is zero. -/
def coeff : Nat → Int
  | 0 => 0
  | n+1 => indeterminate (n+1) + ((n+2 : Nat) : Int) *
      squareCoeff (fun i => if _h : i ≤ n then coeff i else 0) 0 (n+1)
termination_by n => n
decreasing_by omega

theorem coeff_zero : coeff 0 = 0 := by rw [coeff]

theorem coeff_source : SourceEquation coeff := by
  refine ⟨coeff_zero, ?_⟩
  intro n
  cases n with
  | zero => simp [coeff_zero, indeterminate, derivative, timesX, squareCoeff, List.range_succ]
  | succ n =>
    change coeff (n+1) = indeterminate (n+1) + ((n+2 : Nat) : Int) * squareCoeff coeff 0 (n+1)
    conv => lhs; rw [coeff]
    congr 2
    apply square_agrees n (by simp [coeff_zero]) coeff_zero
    intro i hi
    simp [hi]

/-- The series starting in degree one is uniquely determined by the OEIS equation. -/
theorem source_iff (a : Nat → Int) : SourceEquation a ↔ a = coeff := by
  constructor
  · intro h
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact h.1.trans coeff_zero.symm
      | succ n =>
        rw [h.2 (n+1), coeff_source.2 (n+1)]
        simp only [derivative, timesX]
        rw [square_agrees n h.1 coeff_zero (fun i hi => ih i (by omega))]
  · rintro rfl
    exact coeff_source

/-- The integer recurrence recorded by Seiichi Manyama. The summands with
an index zero vanish because the constant coefficient is zero. -/
theorem source_coefficients {a : Nat → Int} (h : SourceEquation a) :
    a 1 = 1 ∧ ∀ n, a (n+2) = ((n+3 : Nat) : Int) * squareCoeff a 0 (n+2) := by
  constructor
  · simpa [indeterminate, derivative, timesX, squareCoeff, List.range_succ, h.1] using h.2 1
  · intro n
    have eqn := h.2 (n+2)
    change a (n+2) = indeterminate (n+2) + ((n+3 : Nat) : Int) * squareCoeff a 0 (n+2) at eqn
    rwa [show indeterminate (n+2) = 0 by simp [indeterminate], Int.zero_add] at eqn

/-- Shift A by its OEIS offset so its first listed term is at position zero. -/
private theorem reduced_step {a : Nat → Int} (h : SourceEquation a) (n : Nat) :
    a (n+2) % 2 = if 2 ∣ n then a (n/2+1) % 2 else 0 := by
  have eqn := (source_coefficients h).2 n
  rw [eqn, Int.mul_emod]
  by_cases he : 2 ∣ n
  · rw [if_pos he]
    obtain ⟨d,rfl⟩ := he
    have oddWeight : ((2*d+3 : Nat) : Int) % 2 = 1 := by omega
    have sq : squareCoeff a 0 (2*d+2) % 2 = a (d+1) % 2 := by
      simpa [show 2*(d+1)=2*d+2 by omega] using square_even a (d+1) 0
    rw [oddWeight, sq]
    simp
  · rw [if_neg he, show ((n+3 : Nat) : Int) % 2 = 0 by omega]
    simp

/-- The OEIS parity conjecture, also valid at the zero constant term. -/
theorem parity {a : Nat → Int} (h : SourceEquation a) (n : Nat) :
    a n % 2 = 1 ↔ ∃ k : Nat, n = 2^k := by
  have oddFirst : a 1 % 2 = 1 := by simp [(source_coefficients h).1]
  cases n with
  | zero =>
    rw [h.1]
    constructor
    · intro impossible
      contradiction
    · rintro ⟨k,hk⟩
      have := Nat.pow_pos (n := k) (by decide : 0 < 2)
      omega
  | succ n =>
    exact coeff_one_iff_binary (fun i => a (i+1) % 2) oddFirst (reduced_step h) (by decide) n

theorem coeff_parity (n : Nat) : coeff n % 2 = 1 ↔ ∃ k : Nat, n = 2^k :=
  parity coeff_source n

theorem first_terms :
    [coeff 1, coeff 2, coeff 3, coeff 4, coeff 5, coeff 6] = [1,3,24,285,4284,75978] := by
  decide +kernel

#print axioms source_coefficients
#print axioms source_iff
#print axioms parity
#print axioms coeff_parity
#print axioms first_terms
end GeneralizedParity.A397588
