import BivariateRigidity

/-! An integral bivariate certificate for the first departure of Paul D. Hanna's
OEIS A119370 from the binary Fuss–Catalan series. -/

namespace GovernedDiscovery.A119370Bivariate

open GovernedDiscovery.BivariateRigidity PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def binaryDriver : Polynomial R := (1 + Polynomial.X)^2

private noncomputable def rows : ℕ → Polynomial R
  | 0 => binaryDriver
  | 1 => Polynomial.X + Polynomial.X^2
  | _+2 => 0

/-- The actual eliminated polynomial is Y²+Y³ over any commutative ring. -/
theorem discrepancy_certificate :
    rowEliminant (rows (R := R)) binaryDriver 1 = Polynomial.X^2 + Polynomial.X^3 := by
  simp only [rowEliminant, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceSub, Nat.reduceAdd, rows, binaryDriver, pow_zero, pow_one, one_mul, mul_one]
  ring

/-- A=1+xA²+x²(A²−A), compared with its Catalan reference B=1+xB².
The first possible discrepancy is exactly +1 at degree three. -/
theorem agrees_through_two_then_plus_one (A B : PowerSeries R)
    (hA : A=1+X*A^2+X^2*(A^2-A)) (hB : B=1+X*B^2) :
    (∀ i ≤ 2, coeff i A = coeff i B) ∧ coeff 3 A - coeff 3 B = 1 := by
  let U := A-1
  let T := B-1
  have u : U = X*rowValue rows 1 U := by
    change A-1 = X*rowValue rows 1 (A-1)
    simp only [rowValue, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      rows, binaryDriver, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_X, pow_zero, pow_one, one_mul]
    calc
      A-1 = (1+X*A^2+X^2*(A^2-A))-1 := congrArg (·-1) hA
      _ = _ := by ring
  have t : T = X*(binaryDriver (R := R)).eval₂ C T := by
    change B-1 = X*binaryDriver.eval₂ C (B-1)
    simp only [binaryDriver, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_X]
    calc
      B-1 = (1+X*B^2)-1 := congrArg (·-1) hB
      _ = _ := by ring
  have one : (binaryDriver (R := R)).coeff 0 = 1 := by simp [binaryDriver, Polynomial.coeff_zero_eq_eval_zero]
  have low (i : ℕ) (hi : i<2) : (rowEliminant (rows (R := R)) binaryDriver 1).coeff i = 0 := by
    rw [discrepancy_certificate, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    simp [show i≠2 by omega, show i≠3 by omega]
  obtain ⟨prefixEq, first⟩ := row_first_discrepancy rows 1 u t one 2 low
  have leading : (rowEliminant (rows (R := R)) binaryDriver 1).coeff 2 = 1 := by
    rw [discrepancy_certificate, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
    simp
  rw [leading] at first
  constructor
  · intro i hi
    exact sub_left_inj.mp (by simpa only [U,T,map_sub] using prefixEq i hi)
  · simpa [U,T,map_sub,coeff_one] using first

#print axioms discrepancy_certificate
#print axioms agrees_through_two_then_plus_one

end GovernedDiscovery.A119370Bivariate
