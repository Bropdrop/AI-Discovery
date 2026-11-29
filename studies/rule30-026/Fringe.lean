import High
namespace Rule30Submission.Fringe
open Polynomial Rule30Submission.MovingPoly Rule30Submission.High

private theorem lead_pair (s : Nat) :
    (kernel (2*s)).coeff s=1 ∧ (kernel (2*s+1)).coeff s=if s%2=0 then 1 else 0 := by
  induction s with
  | zero => simp [kernel]
  | succ s ih =>
    have even_ : (kernel (2*(s+1))).coeff (s+1)=1 := by
      rw [show 2*(s+1)=2*s+2 by omega,kernel,add_mul,one_mul,coeff_add,coeff_add,
        coeff_zero (2*s+1) (s+1) (by omega),coeff_zero (2*s) (s+1) (by omega)]
      simpa using ih.1
    refine ⟨even_,?_⟩
    rw [show 2*(s+1)+1=(2*s+1)+2 by omega,kernel,add_mul,one_mul,coeff_add,coeff_add,
      show 2*s+1+1=2*(s+1) by omega,even_,coeff_zero (2*s+1) (s+1) (by omega)]
    simp only [coeff_X_mul,zero_add,ih.2]
    by_cases e : s%2=0
    · simp [e,show (s+1)%2≠0 by omega,CharTwo.add_self_eq_zero]
    · simp [e,show (s+1)%2=0 by omega]

theorem odd_lead (s : Nat) :
    (kernel (2*s+1)).coeff s = if s%2=0 then 1 else 0 := (lead_pair s).2

theorem shift (k s : Nat) (on : k=2*s+17) :
    (kernel (k+32)).coeff (s+16) =
      (kernel k).coeff s+(if s%2=0 then 1 else 0) := by
  have e := High.stride 4 k
  norm_num only [Nat.reducePow,Nat.reduceMul] at e
  rw [e,add_mul,one_mul,coeff_add,coeff_add,coeff_X_pow_mul,
      coeff_zero k (s+16) (by omega),show k+16=2*(s+16)+1 by omega,odd_lead]
  simp [add_comm,show (s+16)%2=s%2 by omega]

theorem edge (k s : Nat) (on : k=2*s+16) :
    (kernel (k+32)).coeff (s+16) = (kernel k).coeff s+1 := by
  have e := High.stride 4 k
  norm_num only [Nat.reducePow,Nat.reduceMul] at e
  rw [e,add_mul,one_mul,coeff_add,coeff_add,coeff_X_pow_mul,
      coeff_zero k (s+16) (by omega),show k+16=2*(s+16) by omega,(lead_pair (s+16)).1]
  simp [add_comm]

theorem strict (k s : Nat) (h : k<2*s+16) :
    (kernel (k+32)).coeff (s+16)=(kernel k).coeff s := by
  have e := High.high_coeff 4 k s (by norm_num; omega)
  norm_num only [Nat.reducePow,Nat.reduceMul] at e
  exact e

end Rule30Submission.Fringe
