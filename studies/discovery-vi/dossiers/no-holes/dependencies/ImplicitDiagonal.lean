import PointedPolynomialExistence
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Division-free diagonal coefficients for an arbitrary integral implicit polynomial. -/
namespace GovernedDiscovery.ImplicitDiagonal
open Polynomial

noncomputable def row (P : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | n+1 => P^n*(P-X*derivative P)

private theorem zero_on_diagonal (P : Polynomial ℤ) (n : ℕ) :
    (row P (n+1)).coeff (n+1)=0 := by
  have der := congrArg (fun A : Polynomial ℤ => A.coeff n) (derivative_pow P (n+1))
  simp only [coeff_derivative, Nat.add_one_sub_one, mul_assoc, coeff_C_mul, Nat.cast_add,
    Nat.cast_one] at der
  have eq : (P^(n+1)).coeff (n+1) = (P^n*derivative P).coeff n := by
    apply mul_left_cancel₀ (show (n:ℤ)+1 ≠ 0 by omega)
    simpa [mul_comm] using der
  have identity : row P (n+1) = P^(n+1)-X*(P^n*derivative P) := by
    rw [row,pow_succ]; ring
  rw [identity,coeff_sub,coeff_X_mul,eq,sub_self]

private theorem mult_row (P H : Polynomial ℤ) (n : ℕ) :
    (H*row P (n+1)).coeff n = (P*H*row P n).coeff n := by
  cases n with
  | zero => simp [row,mul_comm]
  | succ n =>
    congr 1
    rw [row,row,pow_succ]; ring

/-- A division-free form of univariate Lagrange inversion, directly from the
power series source. The coefficient on the right is a finite polynomial calculation. -/
theorem eval_coeff (P : Polynomial ℤ) {S : PowerSeries ℤ}
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) (n : ℕ) (H : Polynomial ℤ) :
    PowerSeries.coeff n (H.eval₂ PowerSeries.C S) = (H*row P n).coeff n := by
  induction n generalizing H with
  | zero =>
    have h0 : PowerSeries.constantCoeff S=0 := by simpa using congrArg PowerSeries.constantCoeff hS
    rw [row,mul_one,PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.hom_eval₂,h0,
      eval₂_at_zero]
    simp
  | succ n ih =>
    have express : H.eval₂ PowerSeries.C S =
        PowerSeries.X*(P*H.divX).eval₂ PowerSeries.C S + PowerSeries.C (H.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add H,eval₂_add,eval₂_mul,eval₂_X,eval₂_C]
      conv_lhs => lhs; lhs; rw [hS]
      rw [eval₂_mul,mul_assoc]
    rw [express,map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C,
      if_neg (by omega),add_zero,ih]
    have reduce : (H * row P (n+1)).coeff (n+1) = (H.divX*row P (n+1)).coeff n := by
      conv_lhs => rw [← X_mul_divX_add H,add_mul,mul_assoc,coeff_add,coeff_X_mul,coeff_C_mul]
      rw [zero_on_diagonal,mul_zero,add_zero]
    rw [reduce,mult_row]

theorem power_coeff (P : Polynomial ℤ) {S : PowerSeries ℤ}
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) (n k : ℕ) :
    PowerSeries.coeff n (S^k) = (X^k*row P n).coeff n := by
  simpa using eval_coeff P hS n (X^k)

/-- The n-th diagonal coefficient of Y(1-XY P'(Y))/(1-XP(Y)). -/
theorem source_diagonal (P : Polynomial ℤ) {S : PowerSeries ℤ}
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) (n : ℕ) :
    PowerSeries.coeff n S = (X*row P n).coeff n := by
  simpa using power_coeff P hS n 1

#print axioms eval_coeff
#print axioms source_diagonal
end GovernedDiscovery.ImplicitDiagonal
