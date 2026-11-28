import ImplicitCriterion
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The kernel of substitution on bivariate polynomials, represented as
polynomials in x over the polynomial ring in Y. -/

namespace GeneralizedParity.ImplicitCriterion

noncomputable section

abbrev Bivariate (R : Type*) [CommRing R] := Polynomial (Polynomial R)

private def constants (R : Type*) [CommRing R] : R →+* Bivariate R :=
  Polynomial.C.comp Polynomial.C

private def polynomialMaps (R : Type*) [CommRing R] : CoefficientMaps R (Bivariate R) where
  embed := constants R
  aug := (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
  embed_zero := map_zero _
  embed_add := map_add _
  aug_zero := map_zero _
  aug_add := map_add _
  aug_mul := map_mul _
  aug_embed r := by simp [constants]

/-- Encode the coefficient rows as an actual bivariate polynomial. -/
def bivariatePolynomial {R : Type*} [CommRing R] (d : ℕ) (row : ℕ → List R) : Bivariate R :=
  evalRows (constants R) Polynomial.X (Polynomial.C Polynomial.X) d row

/-- The polynomial xY^p-Y+1. -/
def implicitPolynomial (R : Type*) [CommRing R] (p : ℕ) : Bivariate R :=
  Polynomial.X*(Polynomial.C Polynomial.X)^p-Polynomial.C Polynomial.X+1

private theorem eval_of_zeros {A R : Type*} [CommRing R] [CommRing A] (e : R →+* A)
    (z : A) (cs : List R) (h : ∀ c ∈ cs, c=0) : evalList (⇑e) z cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hh := List.forall_mem_cons.mp h
    simp [evalList, hh.1, ih hh.2]

theorem dvd_of_zero_numerator {R : Type*} [CommRing R] (q d : ℕ) (row : ℕ → List R)
    (zeros : ∀ c ∈ numerator (q+1) d row, c=0) :
    implicitPolynomial R (q+1) ∣ bivariatePolynomial d row := by
  let x := (Polynomial.X : Bivariate R)
  let y : Bivariate R := Polynomial.C Polynomial.X
  have h := ideal_certificate (polynomialMaps R) q d x y row
  dsimp only at h
  have n0 := eval_of_zeros (constants R) (y-1) _ zeros
  change evalList (polynomialMaps R).embed (y-1) (numerator (q+1) d row) = 0 at n0
  rw [n0, mul_zero, zero_add] at h
  exact ⟨_,h⟩

private theorem map_evalList {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    (e : K → A) (f : A →+* B) (z : A) (cs : List K) :
    f (evalList e z cs) = evalList (fun c => f (e c)) (f z) cs := by
  induction cs with
  | nil => exact map_zero _
  | cons c cs ih => simp [evalList, ih]

private theorem map_evalRows {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    (e : K → A) (f : A →+* B) (x y : A) (d : ℕ) (row : ℕ → List K) :
    f (evalRows e x y d row) = evalRows (fun c => f (e c)) (f x) (f y) d row := by
  induction d generalizing row with
  | zero => exact map_evalList .. 
  | succ d ih => simp [evalRows, map_evalList, ih]

/-- Any point on D=0 annihilates every polynomial divisible by D, using an actual
ring homomorphism from the bivariate polynomial ring to the target ring. -/
theorem eval_zero_of_dvd {R A : Type*} [CommRing R] [CommRing A] (q d : ℕ)
    (e : R →+* A) (x s : A) (hS : s = 1 + x*s^(q+1)) (row : ℕ → List R)
    (divides : implicitPolynomial R (q+1) ∣ bivariatePolynomial d row) :
    evalRows e x s d row = 0 := by
  obtain ⟨Q,hQ⟩ := divides
  let g : Bivariate R →+* A := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom e s) x
  have gx : g Polynomial.X = x := by simp [g]
  have gy : g (Polynomial.C Polynomial.X) = s := by simp [g]
  have gc : (fun c => g (constants R c)) = e := by funext c; simp [g, constants]
  have gd : g (implicitPolynomial R (q+1)) = 0 := by
    simp only [implicitPolynomial, map_add, map_sub, map_mul, map_pow, map_one, gx, gy]
    grind
  have hp := congrArg g hQ
  rw [map_mul, gd, zero_mul] at hp
  simpa only [bivariatePolynomial, map_evalRows, gx, gy, gc] using hp

#print axioms dvd_of_zero_numerator
#print axioms eval_zero_of_dvd
end
end GeneralizedParity.ImplicitCriterion
