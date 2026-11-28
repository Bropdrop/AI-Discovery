import PrescribedCorrection
import MarkedDigitCarry

namespace GovernedDiscovery.WeightedFuss
open PowerSeries

/-- Rescaling the unweighted fixed point produces a weighted solution. -/
theorem weighted_exists {R : Type*} [CommSemiring R] (d : ℕ) (t : R) :
    ∃ B : PowerSeries R, B=1+C t*X*B^d := by
  obtain ⟨A,ha,_⟩:=GeneralizedParity.existsUnique_with_offset (R:=R) d 0
  refine ⟨rescale t A,?_⟩
  have e : A=1+X*A^d := by simpa using ha
  have w:=congrArg (rescale t) e
  have x : rescale t X=C t*X := by
    ext
    simp only [coeff_rescale,coeff_C_mul,coeff_X]
    split_ifs with h <;> simp [h]
  simpa only [map_add,map_one,map_mul,map_pow,x] using w

private theorem v_mul (p a b : ℕ) (ha : a≠0) (hb : b≠0) :
    (a*b).factorization p=a.factorization p+b.factorization p := by
  simp [Nat.factorization_mul ha hb]

/-- An integer relation with a binomial numerator implies exact nonzero order.
Subtraction is avoided even when the prime divides the denominator. -/
theorem order_from_product (d n p : ℕ) (hd : 2≤d) (t b : ℤ) (ht : t≠0)
    (rel : (((d-1)*n+1:ℕ):ℤ)*b=t^n*((d*n).choose n:ℕ)) :
    b≠0 ∧ b.natAbs.factorization p+((d-1)*n+1).factorization p=
      n*t.natAbs.factorization p+((d*n).choose n).factorization p := by
  have lower:=Nat.le_mul_of_pos_left n (by omega : 0<d)
  have nz := (Nat.choose_pos lower).ne'
  have full : t^n*((d*n).choose n:ℕ)≠(0:ℤ) :=
    mul_ne_zero (pow_ne_zero _ ht) (by exact_mod_cast nz)
  have hb : b≠0 := by intro e; rw [e,mul_zero] at rel; exact full rel.symm
  refine ⟨hb,?_⟩
  have v:=congrArg (fun s : ℤ => s.natAbs.factorization p) rel
  change (((((d-1)*n+1:ℕ):ℤ)*b).natAbs).factorization p=
    ((t^n*((d*n).choose n:ℕ)).natAbs).factorization p at v
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at v
  rw [v_mul p _ _ (by omega) (Int.natAbs_ne_zero.mpr hb),
    v_mul p _ _ (pow_ne_zero _ (Int.natAbs_ne_zero.mpr ht)) nz,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at v
  omega

/-- A digit-sum certificate valid even when p divides (d-1)n+1. -/
theorem digits_from_order (d n p V w : ℕ) (hd : 2≤d) (hp : p.Prime)
    (equation : V+((d-1)*n+1).factorization p = n*w+((d*n).choose n).factorization p) :
    (p-1)*V+MarkedDigitCarry.digitSum p (d*n)+1 =
      (p-1)*(n*w)+MarkedDigitCarry.digitSum p n+MarkedDigitCarry.digitSum p ((d-1)*n+1) := by
  have id : (d-1)*n+n=d*n := by
    calc _ = (d-1+1)*n := by ring
         _ = _ := by rw [show d-1+1=d by omega]
  have bc:=MarkedDigitCarry.binomial_digit_identity hp ((d-1)*n) n
  rw [id] at bc
  have s:=MarkedDigitCarry.digit_sum_succ hp ((d-1)*n)
  have scaled:=congrArg ((p-1)*·) equation
  simp only [Nat.mul_add] at scaled
  omega

#print axioms weighted_exists
#print axioms order_from_product
#print axioms digits_from_order
end GovernedDiscovery.WeightedFuss
