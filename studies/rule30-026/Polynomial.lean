import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

namespace Rule30Submission.WidthPolynomial
open Polynomial

abbrev F := ZMod 2
noncomputable def width (d : Nat) : F[X] :=
  (Chebyshev.C F (d:Int)).comp (X+1)

theorem initial : width 0=0 ∧ width 1=X+1 := by
  constructor
  · simp [width,show (2 : F[X])=0 from CharP.cast_eq_zero _ 2]
  · simp [width]

theorem recurrence (d : Nat) :
    width (d+2) = (X+1)*width (d+1)+width d := by
  simp only [width, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Chebyshev.C_add_two,
    sub_comp,mul_comp,X_comp]
  exact CharTwo.sub_eq_add _ _

-- The two endpoint terms of the product are widths a+2b and a.
theorem addition (a b : Nat) :
    width (a+2*b)+width a=width (a+b)*width b := by
  unfold width
  rw [← mul_comp,Chebyshev.C_mul_C,add_comp]
  rw [show ((a+b:Nat):Int)+(b:Int)=((a+2*b:Nat):Int) by omega,
      show ((a+b:Nat):Int)-(b:Int)=(a:Int) by omega]

theorem doubling (d : Nat) : width (2*d)=width d^2 := by
  simpa [initial.1,pow_two] using addition 0 d

theorem dyadic (d k : Nat) : width (2^k*d)=width d^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, show 2^k*2*d=2*(2^k*d) by ring,doubling,ih,pow_mul]

theorem progression (d m : Nat) :
    width ((m+2)*d)+width (m*d)=width ((m+1)*d)*width d := by
  simpa only [Nat.add_mul,Nat.one_mul] using addition (m*d) d

end Rule30Submission.WidthPolynomial
