import MovingPoly
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Coeff

namespace Rule30Submission.NestCoeff
open Polynomial
abbrev F := ZMod 2

noncomputable def kernel : Nat → F[X]
  | 0 => 1
  | 1 => 1+X
  | n+2 => (1+X)*kernel (n+1)+kernel n

theorem doubling (n : Nat) :
    kernel (2*n+1)=(1+X)*kernel n^2 ∧
    kernel (2*n+2)=kernel (n+1)^2+kernel n^2 := by
  induction n with
  | zero => simp [kernel,pow_two]
  | succ n ih =>
    have p : kernel (2*n+3)=(1+X)*kernel (n+1)^2 := by
      change (1+X)*kernel (2*n+2)+kernel (2*n+1)=_
      rw [ih.1,ih.2,mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    constructor
    · rw [show 2*(n+1)+1=2*n+3 by omega,p]
    · rw [show 2*(n+1)+2=(2*n+2)+2 by omega]
      change (1+X)*kernel (2*n+3)+kernel (2*n+2)=
        ((1+X)*kernel (n+1)+kernel n)^2+kernel (n+1)^2
      rw [p,ih.2,CharTwo.add_sq]; ring

private theorem square_expand (f : F[X]) : f^2=expand F 2 f := by
  rw [← map_frobenius_expand]
  have h : frobenius F 2=RingHom.id F := by
    ext z
    change z^2=z
    exact ZMod.pow_card z
  rw [h,map_id]

private theorem square_odd (f : F[X]) (s : Nat) : (f^2).coeff (2*s+1)=0 := by
  simp [square_expand,coeff_expand (by decide : 0<2),show ¬ 2 ∣ 2*s+1 by omega]

theorem odd_slice (m s : Nat) :
    (kernel (2*m+1)).coeff (2*s+1)=(kernel m).coeff s := by
  rw [(doubling m).1,add_mul,one_mul,coeff_add,coeff_X_mul,square_odd,zero_add,square_expand,
    coeff_expand_mul' (by decide : 0<2)]

theorem even_slice (m s : Nat) :
    (kernel (2*m)).coeff (2*s+1)=0 := by
  cases m with
  | zero => simp [kernel,Polynomial.coeff_one]
  | succ n =>
    rw [show 2*(n+1)=2*n+2 by omega,(doubling n).2,coeff_add,square_odd,square_odd,zero_add]

private theorem const_step (n : Nat) :
    (kernel (n+2)).coeff 0=(kernel (n+1)).coeff 0+(kernel n).coeff 0 := by
  rw [kernel,coeff_add,mul_coeff_zero]; simp

private theorem const_three (n : Nat) : (kernel (n+3)).coeff 0 = (kernel n).coeff 0 := by
  rw [const_step (n+1),const_step n,add_comm,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

private theorem const_value (n : Nat) :
    (kernel n).coeff 0=if (n+1)%3=0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [kernel]
    | 1 => simp [kernel]
    | 2 => simp [kernel,CharTwo.add_self_eq_zero]
    | n+3 =>
      rw [const_three,ih n (by omega),show (n+3+1)%3=(n+1)%3 by omega]

/-- Simultaneous decimation in depth and time for a trailing string of set bits. -/
theorem decimated (r n s : Nat) :
    (kernel n).coeff (2^r*(s+1)-1) =
      if 2^r ∣ n+1 then (kernel ((n+1)/2^r-1)).coeff s else 0 := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have hp := Nat.two_pow_pos r
    have pos : 0 < 2^r*(s+1) := Nat.mul_pos hp (Nat.succ_pos s)
    have step (q : Nat) (hq : 0<q) : 2*q-1=2*(q-1)+1 := by omega
    rw [show 2^(r+1)=2*2^r by rw [Nat.pow_succ]; omega,mul_assoc,
      step _ pos]
    by_cases h : n%2=0
    · obtain ⟨m,hm⟩ : ∃m, n=2*m := ⟨n/2,by omega⟩
      subst n
      have hodd : ¬ 2*2^r ∣ 2*m+1 :=
        fun hd => (by omega : ¬ 2 ∣ 2*m+1) (dvd_trans (dvd_mul_right 2 _) hd)
      simp [even_slice,hodd]
    · obtain ⟨m,hm⟩ : ∃m, n=2*m+1 := ⟨n/2,by omega⟩
      subst n
      rw [odd_slice,ih,show 2*m+1+1=2*(m+1) by omega]
      simp only [Nat.mul_dvd_mul_iff_left (by decide : 0<2),Nat.mul_div_mul_left _ _ (by decide : 0<2)]

/-- The time slice with index 2^r-1 only sees spatial depths congruent to -1
    modulo 2^r; each third such depth vanishes as well. -/
theorem slice (r n : Nat) :
    (kernel n).coeff (2^r-1) =
      if 2^r ∣ n+1 then (if (n+1)/2^r%3=0 then 0 else 1) else 0 := by
  have h := decimated r n 0
  simp only [Nat.zero_add,Nat.mul_one] at h
  rw [h]
  by_cases hd : 2^r ∣ n+1
  · simp only [hd,ite_true]
    have pos : 0 < (n+1)/2^r := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd) (Nat.two_pow_pos r)
    rw [const_value,show (n+1)/2^r-1+1=(n+1)/2^r by omega]
  · simp [hd]

/-- In the first two dyadic depth bands there is a single surviving coefficient. -/
theorem band (r n : Nat) (hn : n+1 < 2*2^r) :
    (kernel n).coeff (2^r-1) = if n=2^r-1 then 1 else 0 := by
  have hp := Nat.two_pow_pos r
  rw [slice]
  by_cases he : n=2^r-1
  · simp [he, Nat.sub_add_cancel (show 1≤2^r by omega), Nat.div_self hp]
  · have hnd : ¬ 2^r ∣ n+1 := by
      rintro ⟨k,hk⟩
      have hk2 : 2≤k := by
        by_contra! e
        interval_cases k <;> simp_all
        omega
      have := Nat.mul_le_mul_left (2^r) hk2
      omega
    simp [he,hnd]

end Rule30Submission.NestCoeff
