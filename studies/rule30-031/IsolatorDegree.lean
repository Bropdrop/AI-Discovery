import IsolatorTrace
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

namespace Rule30Submission.IsolatorDegree
open Polynomial Rule30Submission.IsolatorTrace

private theorem lin : (1+(X:F[X])).natDegree=1 := by simpa only [add_comm (1:F[X]) X,Polynomial.C_1] using Polynomial.natDegree_X_add_C (1:F)

private theorem two : (2:F[X])=0 := CharP.cast_eq_zero _ 2
private theorem even_cast (k : Nat) : ((2*k:Nat):F[X])=0 := by push_cast; rw [two,zero_mul]
private theorem odd_cast (k : Nat) : ((2*k+1:Nat):F[X])=1 := by rw [Nat.cast_add,even_cast,Nat.cast_one,zero_add]

/-- Exact cubic relation between co-terminal filters. -/
theorem cubic (n : Nat) : rev (n+3)+rev (n+1)=(X^2*(1+X))*rev n := by
  change (1+X)*((1+X)*rev (n+1)+X^2*rev n)+X^2*rev (n+1)+rev (n+1)=_
  ring_nf
  simp only [show (2:F[X])=0 by exact CharP.cast_eq_zero _ 2,mul_zero,add_zero,zero_add]

private theorem stride2 (n : Nat) :
    rev (n+4)=(1+X)^2*rev (n+2)+X^4*rev n := by
  change (1+X)*((1+X)*rev (n+2)+X^2*rev (n+1))+X^2*rev (n+2)=_
  rw [show rev (n+2)=(1+X)*rev (n+1)+X^2*rev n by rfl]
  ring_nf
  simp only [show (5:F[X])=1 from odd_cast 2, show (3:F[X])=1 from odd_cast 1,mul_one,two,mul_zero,add_zero]

theorem double (n : Nat) : rev (2*n)=rev n^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [rev]
  | one => simp [rev,pow_two]
  | more n ih jh =>
    rw [show 2*(n+2)=2*n+4 by omega,stride2,show 2*n+2=2*(n+1) by omega,jh,ih,show rev (n+2)=(1+X)*rev (n+1)+X^2*rev n by rfl,CharTwo.add_sq]
    ring_nf
    simp only [two,mul_zero,zero_add,add_zero]

private theorem stride3 (n : Nat) : rev (n+6)=(1+X)*rev (n+3)+X^6*rev n := by
  set a := rev (n+1)
  set b := rev n
  change (1+X)*((1+X)*((1+X)*rev (n+3)+X^2*rev (n+2))+X^2*rev (n+3))+
    X^2*((1+X)*rev (n+3)+X^2*rev (n+2))=_
  change (1+X)*((1+X)*((1+X)*((1+X)*((1+X)*a+X^2*b)+X^2*a)+X^2*((1+X)*a+X^2*b))+
    X^2*((1+X)*((1+X)*a+X^2*b)+X^2*a))+
    X^2*((1+X)*((1+X)*((1+X)*a+X^2*b)+X^2*a)+X^2*((1+X)*a+X^2*b))=
    (1+X)*((1+X)*((1+X)*a+X^2*b)+X^2*a)+X^6*b
  ring_nf
  simp only [show (5:F[X])=1 from odd_cast 2,show (14:F[X])=0 from even_cast 7,show (22:F[X])=0 from even_cast 11,
    show (4:F[X])=0 from even_cast 2,show (20:F[X])=0 from even_cast 10,show (9:F[X])=1 from odd_cast 4,
    show (8:F[X])=0 from even_cast 4,show (10:F[X])=0 from even_cast 5,show (3:F[X])=1 from odd_cast 1,two,
    mul_one,mul_zero,add_zero]

private theorem three : rev 3=1+X := by
  have e := cubic 0
  change rev 3+(1+X)=_*0 at e
  simpa only [mul_zero,CharTwo.add_eq_zero] using e

private theorem val (k : Nat) :
    (rev (6*k+3)).natDegree=6*k+1 ∧ (rev (6*k+6)).natDegree≤6*k+2 := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,three,lin]
    rw [show 6=2*3 by decide,double,three,natDegree_pow,lin]
    decide
  | succ k ih =>
    have small : ((1+(X:F[X]))*rev (6*k+6)).natDegree ≤ 6*k+3 :=
      (natDegree_mul_le ..).trans (by rw [lin]; omega)
    have ne : rev (6*k+3)≠0 := by intro e; rw [e,natDegree_zero] at ih; omega
    have large : ((X:F[X])^6*rev (6*k+3)).natDegree=6*k+7 := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ne,natDegree_X_pow,ih.1]; omega
    have oh : (rev (6*(k+1)+3)).natDegree=6*(k+1)+1 := by
      rw [show 6*(k+1)+3=(6*k+3)+6 by omega,stride3,show 6*k+3+3=6*k+6 by omega,
        natDegree_add_eq_right_of_natDegree_lt (by omega : ((1+(X:F[X]))*rev (6*k+6)).natDegree < (X^6*rev (6*k+3)).natDegree),large]
      omega
    refine ⟨oh,?_⟩
    rw [show 6*(k+1)+6=(6*k+6)+6 by omega,stride3,show 6*k+6+3=6*(k+1)+3 by omega]
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le ..).trans; rw [lin,oh]; omega
    · apply (natDegree_mul_le ..).trans; rw [natDegree_X_pow]; omega

/-- A qualifying width has its first nonzero center coefficient after the
    first two dyadic blocks. The pivot offset is sharp. -/
theorem qualifying (e k : Nat) : (rev (2^e*(6*k+3))).natDegree=2^e*(6*k+1) := by
  induction e with
  | zero => simpa using (val k).1
  | succ e ih =>
    rw [show 2^(e+1)*(6*k+3)=2*(2^e*(6*k+3)) by rw [pow_succ']; ring,
      double,natDegree_pow,ih,pow_succ']; ring

end Rule30Submission.IsolatorDegree
