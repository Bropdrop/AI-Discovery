import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A267515: Rule 137 center-column words

Source: https://oeis.org/A267515 (OEIS Foundation, CC BY-SA 4.0).
Conjectures by Colin Barker, January 16, 2016.
R. J. Mathar identified the recurrence failure at index 62.

The sequence starts at index zero with a single ON cell. The initial
window for time n consists of n OFF cells, the ON cell, and n OFF
cells. Applying the local rule to consecutive triples shrinks that
window until only the center cell remains. The digits from time zero
through time n are read in chronological order in base two, as in the
source's Mathematica FromDigits[digits, 2] program and its initial terms.

Clearing the generating-function denominator states the original
quotient because its constant coefficient is one.
-/

namespace GovernedDiscovery.Prior.A267515

def rule (left middle right : Bool) : Bool :=
  (137 : ℕ).testBit (4 * left.toNat + 2 * middle.toNat + right.toNat)

def step : List Bool → List Bool
  | left :: middle :: right :: rest => rule left middle right :: step (middle :: right :: rest)
  | _ => []

def center (n : ℕ) : Bool :=
  ((step^[n]) (List.replicate n false ++ [true] ++ List.replicate n false)).headD false

def a : ℕ → ℤ
  | 0 => (center 0).toNat
  | n + 1 => 2 * a n + (center (n + 1)).toNat

noncomputable def series : PowerSeries ℤ := PowerSeries.mk a

open PowerSeries in
def Claim : Prop :=
    (∀ n : ℕ, 7 < n → a n = 2 * a (n - 1) + a (n - 7) - 2 * a (n - 8)) ∧
    (series * ((1 - X) * (1 - 2 * X) * (1 + X + X^2 + X^3 + X^4 + X^5 + X^6)) =
      (1 - X + X^2) * (1 + X + X^2))

end GovernedDiscovery.Prior.A267515

/-!
R. J. Mathar reported the first counterexample at index 62 in OEIS A267515
on April 12, 2019. The proposed recurrence forces the center bits seven
steps apart to agree. The two bits at times 55 and 62 differ.
-/

open GovernedDiscovery.Prior.A267515

theorem GovernedDiscovery.Prior.A267515.disproof : ¬ Claim := by
  intro conjecture
  have h := conjecture.1 62 (by decide)
  change 2 * a 61 + (center 62).toNat =
    2 * a 61 + (2 * a 54 + (center 55).toNat) - 2 * a 54 at h
  have bit62 : center 62 = true := by cbv
  have bit55 : center 55 = false := by cbv
  simp only [bit62, bit55, Bool.toNat_true, Bool.toNat_false, Int.natCast_one,
    Int.natCast_zero] at h
  omega

#print axioms GovernedDiscovery.Prior.A267515.disproof
