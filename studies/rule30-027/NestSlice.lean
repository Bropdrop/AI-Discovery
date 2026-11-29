import NestCoeff
import Scale
import Eval

namespace Rule30Submission.NestSlice
open Polynomial Rule30Submission.SourceMemory Rule30Submission.Scale
open Rule30Submission.MovingEval

-- Source pulse at a specified spatial site and a specified absolute age.
def pulse (B : Nat) (y : Int) (t : Nat) : Field := fun x => decide (t=B) && decide (x=y)

private theorem nothing (f : Nat → Field) (h : Nat) (t : Nat)
    (s : ∀ u x, x.natAbs<h → f u x=false) : response f h t 0=false := by
  induction h using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => exact s _ _ (by decide)
  | more n ih jh =>
    rw [response,jh _ (by intro u x e; exact s _ _ (by omega)),
      jh _ (by intro u x e; exact s _ _ (by omega)),ih _ (by intro u x e; exact s _ _ (by omega)),
      s t _ (by omega),s t _ (by omega)]
    rfl

private theorem before (B : Nat) (y : Int) (w t : Nat) (h : w≤y.natAbs) :
    response (pulse B y) w t 0=false := by
  apply nothing
  intro u x e
  simp [pulse,show x≠y by intro eq; subst x; omega]

private theorem boundary (B : Nat) (y : Int) (t : Nat) :
    response (pulse B y) (y.natAbs+1) t 0 = decide (t=B) := by
  cases h : y.natAbs with
  | zero =>
    have eq : y=0 := Int.natAbs_eq_zero.mp h
    simp [response,pulse,eq]
  | succ n =>
    rw [response,before _ _ _ _ (by omega),before _ _ _ _ (by omega),before _ _ _ _ (by omega)]
    rcases le_or_gt 0 y with pos|neg
    · have eq : y=(n+1:Nat) := by omega
      simp [pulse,eq,show -1+ -(n:Int)≠(n:Int)+1 by omega]
    · have eq : y= -((n+1:Nat):Int) := by omega
      simp [pulse,eq,show (n:Int)+1 ≠ -1 + -(n:Int) by omega]

noncomputable def series (n B t : Nat) : ZMod 2 :=
  if t≤B then (NestCoeff.kernel n).coeff (B-t) else 0

private theorem step (n B t : Nat) :
    series (n+2) B t=series (n+1) B (t+1)+series (n+1) B t+series n B t := by
  rcases lt_trichotomy t B with h|e|h
  · obtain ⟨a,eq⟩ : ∃ a,B-t=a+1 := ⟨B-t-1,by omega⟩
    simp [series,show t≤B by omega,show t+1≤B by omega,eq,show B-(t+1)=a by omega,
      NestCoeff.kernel,add_mul,coeff_X_mul,add_comm]
  · subst t
    simp [series,NestCoeff.kernel,add_mul]
  · simp [series,show ¬t≤B by omega,show ¬t+1≤B by omega]

private theorem xb (a b : Bool) : bit (xor a b)=bit a+bit b := by
  cases a <;> cases b <;> decide

theorem kernel_read (B : Nat) (y : Int) (n t : Nat) :
    bit (response (pulse B y) (y.natAbs+1+n) t 0)=series n B t := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero =>
    rw [Nat.add_zero,boundary]
    by_cases e : t=B
    · subst t; simp [series,bit,NestCoeff.kernel]
    · simp [series,bit,NestCoeff.kernel,e,coeff_one]; omega
  | one =>
    change bit (response (pulse B y) (y.natAbs+2) t 0)=_
    rw [response,boundary,boundary,before _ _ _ _ (by omega)]
    have a : (0:Int)-(y.natAbs+1:Nat)≠y := by omega
    have b : (0:Int)+(y.natAbs+1:Nat)≠y := by omega
    simp only [pulse,decide_eq_false a,decide_eq_false b,Bool.and_false,Bool.xor_false,xb]
    by_cases e : t=B
    · subst t; simp [bit,series,NestCoeff.kernel]
    by_cases f : t+1=B
    · subst B; simp [bit,series,NestCoeff.kernel,coeff_one]
    · by_cases g : t≤B
      · have h0 : B-t≠0 := by omega
        have h1 : B-t≠1 := by omega
        simp [bit,e,f,series,g,NestCoeff.kernel,coeff_one,coeff_X,h0,Ne.symm h1]
      · simp [bit,e,f,series,g]
  | more n ih jh =>
    rw [show y.natAbs+1+(n+2)=(y.natAbs+1+n)+2 by omega,response]
    have a : (0:Int)-((y.natAbs+1+n)+1:Nat)≠y := by omega
    have b : (0:Int)+((y.natAbs+1+n)+1:Nat)≠y := by omega
    simp only [pulse,decide_eq_false a,decide_eq_false b,Bool.and_false,Bool.xor_false,xb]
    simp only [show y.natAbs+1+n+1=y.natAbs+1+(n+1) by omega,jh,ih,step]

/-- For a dyadic elapsed age in the newest full dyadic width band the
    complete impulse response is supported on just one reflected pair. -/
theorem young (r w t : Nat) (y : Int) (lo : 2^r ≤ w) (hi : w < 2*2^r) :
    response (pulse (t+(2^r-1)) y) w t 0 = decide (y.natAbs=w-2^r) := by
  have p := Nat.two_pow_pos r
  by_cases h : w≤y.natAbs
  · rw [before _ _ _ _ h,decide_eq_false (show y.natAbs≠w-2^r by omega)]
  · let n := w-y.natAbs-1
    have a : y.natAbs+1+n=w := by dsimp [n]; omega
    have b : n+1<2*2^r := by omega
    have E := kernel_read (t+(2^r-1)) y n t
    rw [a] at E
    simp only [series,Nat.le_add_right,ite_true,Nat.add_sub_cancel_left,NestCoeff.band r n b] at E
    by_cases e : y.natAbs=w-2^r
    · have g : n=2^r-1 := by omega
      simp only [e,decide_true,ite_eq_left g] at E ⊢
      cases X : response (pulse (t+(2^r-1)) y) w t 0 <;> simp_all [bit]
    · have g : n≠2^r-1 := by omega
      simp only [e,decide_false,ite_eq_right g] at E ⊢
      cases X : response (pulse (t+(2^r-1)) y) w t 0 <;> simp_all [bit]

end Rule30Submission.NestSlice
