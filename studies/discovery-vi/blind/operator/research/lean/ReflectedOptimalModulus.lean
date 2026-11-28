import ReflectedPrimaryLifts
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace GovernedDiscovery.ReflectedSquareZero
open PowerSeries GovernedDiscovery.ReflectedSource

private theorem conv (n : ℕ) (P Q : PowerSeries ℤ) :
    coeff n (P*Q) = ∑ i ∈ Finset.range (n+1), coeff i P * coeff (n-i) Q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem recurrence {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b) (n : ℕ) :
    coeff (n+1) A = coeff n (evenPart A * evenPart A) +
      b*coeff n (evenPart A * oddPart A) + coeff n (oddPart A * oddPart A) := by
  unfold Relation at hA
  have h := congrArg (coeff (n+1)) hA
  simpa only [sq,mul_assoc,map_add,coeff_C_mul,coeff_one,if_neg (Nat.succ_ne_zero n),
    zero_add,coeff_succ_X_mul] using h

/-- These two consecutive coefficients detect the square of the parameter integrally. -/
theorem first_obstructions {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b) :
    coeff 4 A=b+3*b^2 ∧ coeff 5 A=2+6*b+7*b^2 := by
  obtain ⟨h0,h1⟩ := initial hA
  have h2 := recurrence hA 1
  norm_num [conv,Finset.sum_range_succ,evenPart,oddPart,h0,h1] at h2
  have h3 := recurrence hA 2
  norm_num [conv,Finset.sum_range_succ,evenPart,oddPart,h0,h1,h2] at h3
  have h4 := recurrence hA 3
  norm_num [conv,Finset.sum_range_succ,evenPart,oddPart,h0,h1,h2,h3] at h4
  have h5 := recurrence hA 4
  norm_num [conv,Finset.sum_range_succ,evenPart,oddPart,h0,h1,h2,h3,h4] at h5
  simp only [if_neg (by decide : ¬ Even (3:ℕ)),if_pos (by decide : Even (4:ℕ))] at h4 h5
  constructor
  · linear_combination h4
  · linear_combination h5

variable {R : Type*} [CommRing R]

/-- The proposed first-order coefficient model over an arbitrary coefficient ring. -/
def Pattern (A : PowerSeries ℤ) (b : ℤ) (f : ℤ →+* R) : Prop := ∀ n : ℕ,
    f (coeff (2*n+2) A) = f b*(catalan n : R) ∧
    f (coeff (2*(n+1)+1) A) = (catalan (n+1) : R) + f b*((n+1).centralBinom : R)

theorem pattern_iff_square_zero {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    (f : ℤ →+* R) : Pattern A b f ↔ (f b)^2=0 := by
  constructor
  · intro hp
    obtain ⟨he,ho⟩ := hp 1
    obtain ⟨h4,h5⟩ := first_obstructions hA
    change f (coeff 4 A) = _ at he
    change f (coeff 5 A) = _ at ho
    rw [h4] at he
    rw [h5] at ho
    have hc₁ : catalan 1=1 := by norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
    have hc₂ : catalan 2=2 := by norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
    have hb₂ : Nat.centralBinom 2=6 := by decide
    simp only [hc₁,hc₂,hb₂,map_add,map_mul,map_pow,map_ofNat,Nat.cast_one,
      Nat.cast_ofNat,mul_one] at he ho
    linear_combination ho - 2*he
  · intro hz n
    exact ⟨positive_even hA f hz n,positive_odd hA f hz n⟩

theorem modulus_iff {A : PowerSeries ℤ} (b m : ℕ) (hA : Relation A (b:ℤ)) :
    Pattern A b (Int.castRingHom (ZMod m)) ↔ m ∣ b^2 := by
  rw [pattern_iff_square_zero hA]
  simpa [← Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (b^2) m)

#print axioms first_obstructions
#print axioms pattern_iff_square_zero
#print axioms modulus_iff
end GovernedDiscovery.ReflectedSquareZero
