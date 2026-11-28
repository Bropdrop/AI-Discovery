import Std

/-!
# Clearing the denominator in the pointed equation S = 1 + x S^p

Polynomials are coefficient lists in ascending degree, with trailing zeroes allowed.
The numerator is computed in the translated variable T = Y - 1. The test uses an
augmentation (constant term for formal series) and injectivity of multiplication by x.
No field or primality assumption occurs in the algebra.
-/

namespace GeneralizedParity.ImplicitCriterion
open Lean.Grind

universe u v
variable {K : Type u} {A : Type v} [CommRing K] [CommRing A]

/-- Evaluate a coefficient list in ascending degree. -/
def evalList (embed : K → A) (z : A) : List K → A
  | [] => 0
  | c :: cs => embed c + z * evalList embed z cs

/-- Add two coefficient lists, preserving high zero coefficients. -/
def addCoeffs : List K → List K → List K
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: addCoeffs xs ys

/-- Multiply a polynomial in T by 1 + T. -/
def timesOnePlus (cs : List K) : List K := addCoeffs cs (0 :: cs)

/-- Multiply a polynomial in T by (1 + T)^n. -/
def timesOnePlusPow : Nat → List K → List K
  | 0, cs => cs
  | n+1, cs => timesOnePlus (timesOnePlusPow n cs)

/-- The coefficients of P(1+T) for the given ordinary polynomial P. -/
def translate : List K → List K
  | [] => []
  | c :: cs => addCoeffs [c] (timesOnePlus (translate cs))

/-- A bivariate polynomial in x and Y presented as a finite sequence of rows P_i(Y).
The parameter d is an upper bound on the degree in x. -/
def evalRows (embed : K → A) (x y : A) : Nat → (Nat → List K) → A
  | 0, row => evalList embed y (row 0)
  | d+1, row => evalList embed y (row 0) + x * evalRows embed x y d (fun i => row (i+1))

/-- Coefficient list in T of Σ_i T^i (1+T)^(p(d-i)) P_i(1+T), where i runs
from zero to d. Substituting T=Y-1 recovers the ordinary numerator. -/
def numerator (p : Nat) : Nat → (Nat → List K) → List K
  | 0, row => translate (row 0)
  | d+1, row => addCoeffs (timesOnePlusPow (p*(d+1)) (translate (row 0)))
      (0 :: numerator p d (fun i => row (i+1)))

/-- The constant embedding and augmentation, with the homomorphism laws used below. -/
structure CoefficientMaps (K : Type u) (A : Type v) [CommRing K] [CommRing A] where
  embed : K → A
  aug : A → K
  embed_zero : embed 0 = 0
  embed_add : ∀ a b, embed (a+b) = embed a + embed b
  aug_zero : aug 0 = 0
  aug_add : ∀ a b, aug (a+b) = aug a + aug b
  aug_mul : ∀ a b, aug (a*b) = aug a * aug b
  aug_embed : ∀ c, aug (embed c) = c

variable (f : CoefficientMaps K A)

private theorem eval_add (t : A) (xs ys : List K) :
    evalList f.embed t (addCoeffs xs ys) = evalList f.embed t xs + evalList f.embed t ys := by
  induction xs generalizing ys with
  | nil => simp only [addCoeffs, evalList]; grind
  | cons x xs ih =>
    cases ys with
    | nil => simp only [addCoeffs, evalList]; grind
    | cons y ys => simp only [addCoeffs, evalList, f.embed_add, ih]; grind

private theorem eval_times (t : A) (cs : List K) :
    evalList f.embed t (timesOnePlus cs) = (1+t) * evalList f.embed t cs := by
  rw [timesOnePlus, eval_add]
  simp only [evalList, f.embed_zero]
  grind

private theorem eval_times_pow (t : A) (n : Nat) (cs : List K) :
    evalList f.embed t (timesOnePlusPow n cs) = (1+t)^n * evalList f.embed t cs := by
  induction n with
  | zero => simp only [timesOnePlusPow, Semiring.pow_zero, Semiring.one_mul]
  | succ n ih => rw [timesOnePlusPow, eval_times, ih, Semiring.pow_succ]; grind

private theorem eval_translate (t : A) (cs : List K) :
    evalList f.embed t (translate cs) = evalList f.embed (1+t) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [translate, eval_add, eval_times, ih]; simp only [evalList]; grind

/-- The exact denominator-clearing identity for every finite input polynomial. -/
theorem clearing_identity (p d : Nat) (x s : A) (fixed : s = 1 + x*s^p)
    (row : Nat → List K) :
    evalList f.embed (s-1) (numerator p d row) = s^(p*d) * evalRows f.embed x s d row := by
  have addBack : 1+(s-1)=s := by grind
  induction d generalizing row with
  | zero =>
    simp only [numerator, evalRows, eval_translate, addBack, Nat.mul_zero,
      Semiring.pow_zero, Semiring.one_mul]
  | succ d ih =>
    rw [numerator, eval_add, eval_times_pow, eval_translate, addBack]
    simp only [evalList, f.embed_zero, ih, evalRows, Nat.mul_succ, Semiring.pow_add]
    have step : s-1 = x*s^p := by grind
    rw [step]
    grind

private theorem eval_zero_iff (t : A) (t0 : f.aug t = 0)
    (cancel : ∀ u : A, t*u = 0 → u=0) (cs : List K) :
    evalList f.embed t cs = 0 ↔ ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp [evalList]
  | cons c cs ih =>
    constructor
    · intro h
      change f.embed c + t * evalList f.embed t cs = 0 at h
      have aug := congrArg f.aug h
      rw [f.aug_add, f.aug_embed, f.aug_mul, t0, f.aug_zero] at aug
      have hz : c = 0 := by grind
      have eh : evalList f.embed t cs = 0 := by
        apply cancel
        rw [hz, f.embed_zero] at h
        grind
      simpa only [List.forall_mem_cons] using And.intro hz (ih.mp eh)
    · intro h
      have hh := List.forall_mem_cons.mp h
      rw [evalList, hh.1, f.embed_zero, ih.mpr hh.2]
      grind

/-- Test the algebraic relation P(x,S)=0 by checking the coefficients of its computed
numerator. For formal series, aug is the constant term and multiplication by x shifts
coefficients. The theorem also applies to any augmented ring with these properties. -/
theorem zero_iff_numerator (p d : Nat) (x s : A) (positive : 0 < p)
    (fixed : s = 1 + x*s^p) (augDiff : f.aug (s-1) = 0)
    (cancelX : ∀ u : A, x*u=0 → u=0) (row : Nat → List K) :
    evalRows f.embed x s d row = 0 ↔ ∀ c ∈ numerator p d row, c=0 := by
  have unitS : ∃ v : A, s*v=1 := by
    obtain ⟨q, rfl⟩ : ∃ q, p=q+1 := ⟨p-1, by omega⟩
    refine ⟨1-x*s^q, ?_⟩
    rw [Semiring.pow_succ] at fixed
    grind
  obtain ⟨v, hv⟩ := unitS
  have cancelPow (k : Nat) (u : A) (h : s^k*u=0) : u=0 := by
    have hi : s^k*v^k=1 := by
      rw [← CommSemiring.mul_pow, hv, Semiring.one_pow]
    grind
  have cancelDiff (u : A) (h : (s-1)*u=0) : u=0 := by
    have h' : x*(s^p*u)=0 := by grind
    exact cancelPow p u (cancelX _ h')
  rw [← eval_zero_iff f _ augDiff cancelDiff, clearing_identity f p d x s fixed]
  exact ⟨fun h => by rw [h, Semiring.mul_zero], cancelPow _ _⟩

/-- A polynomial cofactor for the denominator-clearing identity prior to imposing
the relation D=xY^p-Y+1. No division operation is used. -/
def clearingCofactor (embed : K → A) (x y : A) (p : Nat) : Nat → (Nat → List K) → A
  | 0, _ => 0
  | d+1, row => y^(p*d) * evalRows embed x y d (fun i => row (i+1)) +
      (y-1)*clearingCofactor embed x y p d (fun i => row (i+1))

/-- Polynomial identity in free x and y, including the explicit multiple of D. -/
theorem free_clearing_identity (p d : Nat) (x y : A) (row : Nat → List K) :
    y^(p*d) * evalRows f.embed x y d row =
      evalList f.embed (y-1) (numerator p d row) +
      (x*y^p-y+1) * clearingCofactor f.embed x y p d row := by
  have addBack : 1+(y-1)=y := by grind
  induction d generalizing row with
  | zero =>
    rw [numerator, eval_translate, addBack, clearingCofactor, evalRows, Nat.mul_zero,
      Semiring.pow_zero]
    grind
  | succ d ih =>
    let tail := fun i => row (i+1)
    have sub := ih tail
    dsimp [tail] at sub
    rw [numerator, eval_add, eval_times_pow, eval_translate, addBack, clearingCofactor,
      evalRows, Nat.mul_succ, Semiring.pow_add]
    simp only [evalList, f.embed_zero]
    grind

/-- Finite geometric sum, starting with its constant coefficient. -/
def geometric (z : A) : Nat → A
  | 0 => 0
  | n+1 => geometric z n + z^n

private theorem geometric_identity (z : A) (n : Nat) : (1-z)*geometric z n = 1-z^n := by
  induction n with
  | zero => simp only [geometric, Semiring.pow_zero]; grind
  | succ n ih => rw [geometric, Semiring.pow_succ]; grind

/-- A division-free Bézout identity in the free polynomial variables x and y.
When the numerator is the zero polynomial, the displayed polynomial expressions
give an explicit cofactor of D. Setting q=p-1 makes the exponent in D equal to p. -/
theorem ideal_certificate (q d : Nat) (x y : A) (row : Nat → List K) :
    let p := q+1
    let n := p*d
    let D := x*y^p-y+1
    let w := 1-x*y^q
    let P := evalRows f.embed x y d row
    let N := evalList f.embed (y-1) (numerator p d row)
    P = w^n*N + D*(w^n*clearingCofactor f.embed x y p d row + geometric (y*w) n*P) := by
  dsimp only
  let w := 1-x*y^q
  let D := x*y^(q+1)-y+1
  let n := (q+1)*d
  let P := evalRows f.embed x y d row
  let N := evalList f.embed (y-1) (numerator (q+1) d row)
  let C := clearingCofactor f.embed x y (q+1) d row
  change P = w^n*N + D*(w^n*C + geometric (y*w) n * P)
  have cleared : y^n*P = N+D*C := free_clearing_identity f (q+1) d x y row
  have yz : 1-y*w = D := by
    dsimp only [D,w]; rw [Semiring.pow_succ]; grind
  have geo := geometric_identity (y*w) n
  rw [yz, CommSemiring.mul_pow] at geo
  grind

#print axioms free_clearing_identity
#print axioms ideal_certificate
#print axioms clearing_identity
#print axioms zero_iff_numerator
end GeneralizedParity.ImplicitCriterion
