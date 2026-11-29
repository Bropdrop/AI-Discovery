import Eval
import PeriodEcho
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace Rule30Submission.IsolatorTrace
open Polynomial Rule30Submission.MovingEval Rule30Submission.PeriodEcho
abbrev F := ZMod 2

/-- Reversing the width-n echo about its terminal age moves the two-tick
    delay onto the lower-width polynomial. -/
noncomputable def rev : Nat → F[X]
  | 0 => 0
  | 1 => 1+X
  | n+2 => (1+X)*rev (n+1)+X^2*rev n

theorem degree_bound (n : Nat) : (rev n).natDegree≤n := by
  have lin : (1+(X:F[X])).natDegree≤1 := natDegree_add_le_of_degree_le (by simp) (by simp)
  induction n using Nat.twoStepInduction with
  | zero => simp [rev]
  | one => exact lin
  | more n ih jh =>
    rw [rev]
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le ..).trans
      omega
    · apply (natDegree_mul_le ..).trans
      simp only [natDegree_X_pow]; omega

private theorem top_step (n : Nat) : (rev (n+2)).coeff (n+2)=
    (rev (n+1)).coeff (n+1)+(rev n).coeff n := by
  rw [rev,add_mul,one_mul,coeff_add,coeff_add,coeff_X_mul,
    coeff_X_pow_mul,coeff_eq_zero_of_natDegree_lt
      (show (rev (n+1)).natDegree<n+2 from (degree_bound _).trans_lt (by omega)),zero_add]

private theorem top_three (n : Nat) : (rev (n+3)).coeff (n+3)=(rev n).coeff n := by
  rw [top_step (n+1),top_step n,add_comm,←add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem top (n : Nat) : (rev n).coeff n=if n%3=0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [rev]
    | 1 => simp [rev,coeff_one]
    | 2 =>
      rw [top_step 0]
      simp [rev,coeff_one]
    | n+3 => rw [top_three,ih n (by omega),show (n+3)%3=n%3 by omega]

/-- This evaluates a polynomial on the finite prefix f(0),...,f(C): index
    zero is the terminal value. No negative-time values enter. -/
noncomputable def eval (p : F[X]) (f : Nat→Bool) (C : Nat) : F :=
  ∑ i ∈ Finset.range (C+1), p.coeff i * bit (f (C-i))

theorem eval_add (p q : F[X]) (f : Nat→Bool) (C : Nat) :
    eval (p+q) f C=eval p f C+eval q f C := by
  simp [eval,add_mul,Finset.sum_add_distrib]

theorem eval_X (p : F[X]) (f : Nat→Bool) (C : Nat) :
    eval (X*p) f (C+1)=eval p f C := by
  unfold eval
  rw [Finset.sum_range_succ']
  simp only [coeff_X_mul,coeff_X_mul_zero,zero_mul,add_zero,Nat.add_sub_add_right]

private theorem eval_one (f : Nat→Bool) (C : Nat) : eval 1 f C=bit (f C) := by
  simp [eval,coeff_one]

private theorem bit_sum (a b : Bool) : bit (xor a b)=bit a+bit b := by
  cases a <;> cases b <;> decide

theorem semantics (n C : Nat) (f : Nat→Bool) (hn : n≤C) :
    eval (rev n) f C=bit (echo n f (C-n)) := by
  induction n using Nat.twoStepInduction generalizing C with
  | zero => simp [rev,eval,echo,bit]
  | one =>
    obtain ⟨m,rfl⟩ : ∃m,C=m+1 := ⟨C-1,by omega⟩
    rw [rev,eval_add,eval_one,show (X:F[X])=X*1 by simp,eval_X,eval_one]
    simp [echo,bit_sum]
  | more n ih jh =>
    obtain ⟨m,rfl⟩ : ∃m,C=m+2 := ⟨C-2,by omega⟩
    have hj : n≤m := by omega
    rw [rev,add_mul,one_mul,pow_two,mul_assoc,eval_add,eval_add,eval_X,eval_X,eval_X,
      jh (m+2) (by omega),jh (m+1) (by omega),ih m hj]
    rw [show m+2-(n+1)=(m-n)+1 by omega,show m+1-(n+1)=m-n by omega,
      show m+2-(n+2)=m-n by omega,echo,bit_sum,bit_sum]

end Rule30Submission.IsolatorTrace
