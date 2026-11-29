import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

namespace Rule30Submission.MovingPoly
open Polynomial

abbrev F := ZMod 2
noncomputable def kernel : Nat → F[X]
  | 0 => 1
  | 1 => 1
  | n+2 => kernel (n+1)+(1+X)*kernel n

-- The odd subsequence is the Frobenius square; the even neighbor closes the induction.
theorem frobenius_pair (n : Nat) :
    kernel (2*n+1) = kernel n^2 ∧
    kernel (2*n+2) = kernel (n+1)^2+(1+X)*kernel n^2 := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have p : kernel (2*n+3) = kernel (n+1)^2 := by
      change kernel (2*n+2)+(1+X)*kernel (2*n+1) = _
      rw [ih.1,ih.2]
      simp [add_assoc,CharTwo.add_self_eq_zero]
    constructor
    · simpa only [show 2*(n+1)+1=2*n+3 by omega] using p
    · rw [show 2*(n+1)+2=(2*n+2)+2 by omega]
      change kernel (2*n+3)+(1+X)*kernel (2*n+2) =
        (kernel (n+1)+(1+X)*kernel n)^2+(1+X)*kernel (n+1)^2
      rw [p,ih.2,CharTwo.add_sq]; ring

theorem unit_family (n : Nat) : kernel (2^n-1)=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2^(n+1)-1=2*(2^n-1)+1 by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega,
      (frobenius_pair _).1,ih,one_pow]

theorem monomial_family (n : Nat) : kernel (3*2^n-1)=X^(2^n) := by
  induction n with
  | zero => simp [kernel,← add_assoc,CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [show 3*2^(n+1)-1=2*(3*2^n-1)+1 by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega,
      (frobenius_pair _).1,ih,Nat.pow_succ,pow_mul]

-- Apply the same recurrence with X acting as an s-tick shift.
def read (s : Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0,f,t => f t
  | 1,f,t => f t
  | n+2,f,t => xor (read s (n+1) f t) (xor (read s n f (t+s)) (read s n f t))

abbrev action := read 1

theorem read_pair (s n : Nat) (f : Nat → Bool) (t : Nat) :
    read s (2*n+1) f t=read (2*s) n f t ∧
    read s (2*n+2) f t=xor (read (2*s) (n+1) f t)
      (xor (read (2*s) n f (t+s)) (read (2*s) n f t)) := by
  induction n generalizing t with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p (u : Nat) : read s (2*n+3) f u=read (2*s) (n+1) f u := by
      change xor (read s (2*n+2) f u) (xor (read s (2*n+1) f (u+s)) (read s (2*n+1) f u))=_
      rw [(ih _).2,(ih _).1,(ih _).1]; simp
    constructor
    · rw [show 2*(n+1)+1=2*n+3 by omega,p]
    · rw [show 2*(n+1)+2=(2*n+2)+2 by omega]
      change xor (read s (2*n+3) f t) (xor (read s (2*n+2) f (t+s)) (read s (2*n+2) f t)) =
        xor (xor (read (2*s) (n+1) f t) (xor (read (2*s) n f (t+2*s)) (read (2*s) n f t)))
        (xor (read (2*s) (n+1) f (t+s)) (read (2*s) (n+1) f t))
      rw [p,(ih _).2,(ih _).2,show t+s+s=t+2*s by omega]
      exact (by decide : ∀ a b c d e : Bool, xor a (xor (xor b (xor c d)) (xor a (xor d e))) =
        xor (xor a (xor c e)) (xor b a)) _ _ _ _ _

private theorem unshifted (n s t : Nat) (f : Nat → Bool) : read s (2^n-1) f t = f t := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [show 2^(n+1)-1=2*(2^n-1)+1 by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega,
      (read_pair s (2^n-1) f t).1,ih]

private theorem shifted (n s t : Nat) (f : Nat → Bool) :
    read s (3*2^n-1) f t = f (t+s*2^n) := by
  induction n generalizing s with
  | zero => simp [read,Bool.xor_comm]
  | succ n ih =>
    rw [show 3*2^(n+1)-1=2*(3*2^n-1)+1 by have := Nat.two_pow_pos n; rw [Nat.pow_succ]; omega,
      (read_pair s (3*2^n-1) f t).1,ih]
    congr 1; rw [Nat.pow_succ]; ring

theorem unshifted_read (n t : Nat) (f : Nat → Bool) : action (2^n-1) f t = f t :=
  unshifted n 1 t f

theorem shifted_read (n t : Nat) (f : Nat → Bool) : action (3*2^n-1) f t = f (t+2^n) := by
  simpa only [Nat.one_mul] using shifted n 1 t f

end Rule30Submission.MovingPoly
