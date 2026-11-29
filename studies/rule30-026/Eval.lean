import MovingPoly
import Mathlib.Algebra.Polynomial.Coeff

namespace Rule30Submission.MovingEval
open Polynomial
open Rule30Submission.MovingPoly
open scoped BigOperators

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem xor_bit (a b : Bool) : bit (xor a b)=bit a+bit b := by
  cases a <;> cases b <;> decide

noncomputable def weighted (p : (ZMod 2)[X]) (f : Nat → Bool) (t n : Nat) : ZMod 2 :=
  ∑ i ∈ Finset.range n, p.coeff i * bit (f (t+i))

private theorem sum_add (p q : (ZMod 2)[X]) (f : Nat → Bool) (t n : Nat) :
    weighted (p+q) f t n=weighted p f t n+weighted q f t n := by
  simp [weighted,add_mul,Finset.sum_add_distrib]

private theorem sum_X (p : (ZMod 2)[X]) (f : Nat → Bool) (t n : Nat) :
    weighted (X*p) f t (n+1)=weighted p f (t+1) n := by
  unfold weighted
  rw [Finset.sum_range_succ']
  simp only [coeff_X_mul, coeff_X_mul_zero,zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [show t+(i+1)=(t+1)+i by omega]

private theorem sum_one (f : Nat → Bool) (t n : Nat) (h : 0<n) :
    weighted 1 f t n=bit (f t) := by
  simp [weighted,coeff_one, h]

theorem evaluate (k : Nat) (f : Nat → Bool) (t n : Nat) (hn : k<n) :
    bit (action k f t) = ∑ i ∈ Finset.range n, (kernel k).coeff i * bit (f (t+i)) := by
  change bit (read 1 k f t)=weighted (kernel k) f t n
  induction k using Nat.twoStepInduction generalizing t n with
  | zero => exact (sum_one f t n hn).symm
  | one => exact (sum_one f t n (by omega)).symm
  | more k ih prev =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    simp only [MovingPoly.read,xor_bit,kernel,add_mul,one_mul,sum_add,sum_X]
    rw [prev t (m+1) (by omega),ih (t+1) m (by omega),ih t (m+1) (by omega),add_comm (weighted (kernel k) f (t+1) m)]

end Rule30Submission.MovingEval
