import MovingPoly
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Coeff

namespace Rule30Submission.High
open Polynomial Rule30Submission.MovingPoly

theorem degree_bound (k : Nat) : (kernel k).natDegree ≤ k/2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one => simp [kernel]
  | more k ih jh =>
    rw [kernel]
    apply natDegree_add_le_of_degree_le
    · omega
    · apply (natDegree_mul_le ..).trans
      have h : ((1+X : F[X])).natDegree ≤ 1 := by
        exact natDegree_add_le_of_degree_le (by simp) (by simp)
      omega

theorem coeff_zero (k s : Nat) (short : k<2*s) :
    (kernel k).coeff s=0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have := degree_bound k
  omega

-- Squaring the step recurrence doubles its stride in characteristic two.
theorem stride (n k : Nat) :
    kernel (k+2*(2^n)) = kernel (k+2^n)+(1+X^(2^n))*kernel k := by
  induction n generalizing k with
  | zero => simp [kernel]
  | succ n ih =>
    let p := 2^n
    have s (i : Nat) : kernel (i+2*p) = kernel (i+p)+(1+X^p)*kernel i := ih i
    rw [show 2^(n+1)=2*p by dsimp [p]; rw [Nat.pow_succ]; omega,
      show k+2*(2*p)=(k+2*p)+2*p by omega,s (k+2*p),
      show k+2*p+p=(k+p)+2*p by omega,s (k+p),show k+p+p=k+2*p by omega]
    let u : F[X] := 1+X^p
    have sq : 1+(X: F[X])^(2*p)=u^2 := by
      simp [u,CharTwo.add_sq,pow_mul,show 2*p=p*2 by omega]
    rw [sq]
    change (kernel (k+2*p)+u*kernel (k+p))+u*kernel (k+2*p) =
      kernel (k+2*p)+u^2*kernel k
    rw [s k]
    change (kernel (k+p)+u*kernel k+u*kernel (k+p)) + u*(kernel (k+p)+u*kernel k) =
      kernel (k+p)+u*kernel k+u^2*kernel k
    have twice : u*kernel (k+p)+u*kernel (k+p)=0 := CharTwo.add_self_eq_zero _
    linear_combination twice

theorem high_coeff (n k s : Nat) (bound : k<2*s+2^n) :
    (kernel (k+2*2^n)).coeff (s+2^n) = (kernel k).coeff s := by
  have hp := Nat.two_pow_pos n
  rw [stride n k,add_mul,one_mul,coeff_add,coeff_add,coeff_X_pow_mul,
    coeff_zero (k+2^n) (s+2^n) (by omega),coeff_zero k (s+2^n) (by omega)]
  simp

theorem repeat_coeff (k s : Nat) (bound : k≤2*s+17) :
    (kernel (k+512)).coeff (s+256)=(kernel k).coeff s := by
  have e := high_coeff 8 k s (by norm_num; omega)
  norm_num only [Nat.reducePow,Nat.reduceMul] at e
  exact e

end Rule30Submission.High
