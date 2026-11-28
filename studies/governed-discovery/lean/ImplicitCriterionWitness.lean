import ImplicitCriterion

/-!
# Locating the first failed coefficient

If the translated numerator begins with r zeros followed by c, its defining
series residual is x^r times a series with constant coefficient c.
-/

namespace GeneralizedParity.ImplicitCriterion
open Lean.Grind

universe u v
variable {K : Type u} {A : Type v} [CommRing K] [CommRing A]
variable (f : CoefficientMaps K A)

private theorem eval_prepend_zeros (t : A) (r : Nat) (cs : List K) :
    evalList f.embed t (List.replicate r 0 ++ cs) = t^r*evalList f.embed t cs := by
  induction r with
  | zero => simp [Semiring.pow_zero, Semiring.one_mul]
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, evalList, f.embed_zero, ih, Semiring.pow_succ]
    grind

private theorem aug_pow (one : f.aug 1=1) (s : A) (k : Nat) :
    f.aug (s^k) = (f.aug s)^k := by
  induction k with
  | zero => simp only [Semiring.pow_zero, one]
  | succ k ih => simp only [Semiring.pow_succ, f.aug_mul, ih]

/-- Assumes the numerator starts with r zeros and a coefficient c, with arbitrary
higher coefficients. The explicit factorization also applies when c=0. -/
theorem locate_coefficient (q d r : Nat) (c : K) (x s : A)
    (one : f.aug 1=1) (x0 : f.aug x=0) (fixed : s=1+x*s^(q+1))
    (row : Nat → List K) (tail : List K)
    (digits : numerator (q+1) d row = List.replicate r 0 ++ c::tail) :
    ∃ u : A, evalRows f.embed x s d row = x^r*u ∧ f.aug u=c := by
  let p := q+1
  let w := 1-x*s^q
  let n := p*d
  let t := s-1
  have shift : t = x*s^p := by dsimp [t, p]; grind
  have wun : s*w=1 := by
    dsimp only [w]; rw [Semiring.pow_succ] at fixed; grind
  have sOne : f.aug s = 1 := by
    have h := congrArg f.aug fixed
    rw [f.aug_add, one, f.aug_mul, x0] at h
    grind
  have wOne : f.aug w = 1 := by
    have h := congrArg f.aug wun
    rw [f.aug_mul, sOne, one] at h
    grind
  have tZero : f.aug t = 0 := by rw [shift, f.aug_mul, x0]; grind
  have inv : s^n*w^n=1 := by rw [← CommSemiring.mul_pow, wun, Semiring.one_pow]
  let head := f.embed c + t*evalList f.embed t tail
  refine ⟨w^n*(s^p)^r*head, ?_, ?_⟩
  · have clear : evalList f.embed t (numerator p d row) =
        s^n*evalRows f.embed x s d row := clearing_identity f p d x s fixed row
    rw [digits, eval_prepend_zeros, evalList] at clear
    change t^r*head = s^n*evalRows f.embed x s d row at clear
    rw [shift, CommSemiring.mul_pow] at clear
    grind
  · have headVal : f.aug head = c := by
      dsimp only [head]; rw [f.aug_add, f.aug_embed, f.aug_mul, tZero]; grind
    rw [f.aug_mul, f.aug_mul, aug_pow f one, aug_pow f one,
      aug_pow f one, headVal, sOne, wOne]
    simp only [Semiring.one_pow]; grind

#print axioms locate_coefficient
end GeneralizedParity.ImplicitCriterion
