import Std

/-!
# Algebraic certificate for Mathar's recurrence for OEIS A168505

P = (1+x)(y−1) − (x−x²)y² is the defining quadratic. The gradient with
respect to y has constant coefficient one on the normalized branch. The
theorem below works in every commutative differential ring in which this
gradient can be canceled. In Q[[x]] it is a unit.
-/
namespace GovernedDiscovery.RecurrenceCertificate

variable {R : Type} [Lean.Grind.CommRing R]

def equation (x y : R) : R := (1+x)*(y-1)-(x-x*x)*(y*y)
def gradient (x y : R) : R := 1+x-2*(x-x*x)*y
def tangent (x y dy : R) : R := y-1-(1-2*x)*(y*y)+gradient x y*dy
def lead (x : R) : R := 1-3*x+3*x^2+3*x^3-4*x^4
def weight (x : R) : R := 1-3*x+3*x^2-3*x^3-2*x^4
def boundary (x : R) : R := 1-x-3*x^2-x^3

/-- An integer polynomial identity. Substitution in any commutative ring is valid. -/
theorem elimination (x y dy : R) :
    gradient x y * (x*lead x*dy+weight x*y-boundary x) =
      x * lead x * tangent x y dy + (4*x^4-8*x^3+x^2-2*x+1) * equation x y := by
  unfold gradient tangent lead weight boundary equation
  unfold gradient
  grind

/-- Differentiation of the source equation yields the exact Euler differential identity.
Here D(x)=1 and D fixes 0 and 1. Its additive and Leibniz laws are explicit. -/
theorem euler_identity (x y : R) (D : R → R)
    (zero : D 0 = 0) (one : D 1 = 0) (var : D x = 1)
    (plus : ∀ a b, D (a+b)=D a + D b) (minus : ∀ a b, D (a-b)=D a-D b)
    (times : ∀ a b, D (a*b)=D a*b+a*D b)
    (source : equation x y=0)
    (cancel : ∀ u : R, gradient x y * u=0 → u=0) :
    x*lead x*D y + weight x*y = boundary x := by
  have ds := congrArg D source
  unfold equation at ds
  simp only [minus,times,plus,zero,one,var] at ds
  have t : tangent x y (D y)=0 := by
    unfold tangent gradient
    grind
  have e := elimination x y (D y)
  rw [t,source] at e
  have z := cancel (x*lead x*D y+weight x*y-boundary x) (by grind)
  grind

#print axioms elimination
#print axioms euler_identity
end GovernedDiscovery.RecurrenceCertificate
