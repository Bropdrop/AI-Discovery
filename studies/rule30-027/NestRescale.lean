import NestSlice

namespace Rule30Submission.NestRescale
open Rule30Submission.NestSlice Rule30Submission.MovingEval Rule30Submission.Scale

private theorem outside (B : Nat) (y : Int) (w t : Nat) (h : w≤y.natAbs) :
    response (pulse B y) w t 0=false := by
  induction w using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => simp [response,pulse,show (0:Int)≠y by omega]
  | more n ih jh =>
    rw [response,jh _ (by omega),jh _ (by omega),ih _ (by omega)]
    simp only [pulse,decide_eq_false (show (0:Int)-(n+1:Nat)≠y by omega),
      decide_eq_false (show (0:Int)+(n+1:Nat)≠y by omega),Bool.and_false,Bool.xor_false]

private theorem read (B y t s w : Nat) (x : Int) (hx : x.natAbs=y)
    (hw : y<w) (hB : B=t+s) :
    bit (response (pulse B x) w t 0)=(NestCoeff.kernel (w-y-1)).coeff s := by
  have e := kernel_read B x (w-y-1) t
  rw [show x.natAbs+1+(w-y-1)=w by omega] at e
  simpa [series,hB] using e

private theorem inj {x y : Bool} (e : bit x=bit y) : x=y := by
  cases x <;> cases y <;> simp_all [bit]

/-- A dyadic rescaling of the full single-emission kernel. At elapsed ages
    one short of a multiple of p, only spatial sites on the p-lattice survive;
    their exact weights are those of the smaller cone. -/
theorem site (r d t s : Nat) (y : Int) :
    response (pulse (t+(2^r*(s+1)-1)) y) (2^r*d) t 0 =
      if 2^r∣y.natAbs then response (pulse (t+s) ((y.natAbs/2^r:Nat):Int)) d t 0 else false := by
  let p := 2^r
  have pp : 0<p := Nat.two_pow_pos r
  change response (pulse (t+(p*(s+1)-1)) y) (p*d) t 0 =
    if p∣y.natAbs then response (pulse (t+s) ((y.natAbs/p:Nat):Int)) d t 0 else false
  by_cases out : p*d≤y.natAbs
  · rw [outside _ _ _ _ out]
    by_cases z : p∣y.natAbs
    · rw [ite_eq_left z,outside]
      simp only [Int.natAbs_natCast]
      exact (Nat.le_div_iff_mul_le pp).mpr (by simpa [Nat.mul_comm] using out)
    · rw [ite_eq_right z]
  · have inside : y.natAbs < p*d := by omega
    apply inj
    rw [read _ _ _ _ _ _ rfl inside rfl,NestCoeff.decimated]
    change (if p ∣ p*d-y.natAbs-1+1 then
      (NestCoeff.kernel ((p*d-y.natAbs-1+1)/p-1)).coeff s else 0)=_
    rw [show p*d-y.natAbs-1+1=p*d-y.natAbs by omega]
    by_cases z : p∣y.natAbs
    · obtain ⟨v,hv⟩ := z
      have vd : v<d := Nat.lt_of_mul_lt_mul_left (by simpa [hv] using inside)
      have vv : y.natAbs/p=v := by simp [hv,Nat.mul_div_cancel_left _ pp]
      have hs : p*d-y.natAbs=p*(d-v) := by rw [hv,Nat.mul_sub]
      rw [ite_eq_left (show p∣y.natAbs from ⟨v,hv⟩),hs,ite_eq_left (dvd_mul_right _ _),vv,
        Nat.mul_div_cancel_left _ pp]
      exact (read _ v _ _ _ (v:Int) (by simp) vd rfl).symm
    · have nz : ¬p∣p*d-y.natAbs := by
        intro e
        have z' := Nat.dvd_sub (dvd_mul_right p d) e
        rw [show p*d-(p*d-y.natAbs)=y.natAbs by omega] at z'
        exact z z'
      rw [ite_eq_right z,ite_eq_right nz]; rfl

end Rule30Submission.NestRescale
