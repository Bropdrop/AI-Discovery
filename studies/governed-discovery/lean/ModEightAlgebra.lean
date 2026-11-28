import Std

namespace GeneralizedParity.ModEight
open Lean.Grind
variable {R : Type} [CommRing R] [IsCharP R 8]

private theorem normalizeE (t z e o : R) :
    2*t*z*e*o = 2*(t*z*e*o) := by grind only
private theorem squareE (u : R) : (1+2*u)^2 = 1+4*(u+u^2) := by grind only
private theorem diff_squares (a b z : R) :
    (a-b)*(1-z*(a+b))=(a-z*a^2)-(b-z*b^2) := by grind only
private theorem subtract_tail (a b : R) : (a+b)-b=a := by grind only
private theorem square_mod_eight (a b : R) : (a+4*b)^2 = a^2 := by grind only
private theorem redundant (a b : R) : 4*((a+2*b)+(a+2*b)^2)=4*(a+a^2) := by grind only
private theorem distribute (t z o u : R) :
    t*z*(1+2*u)*o=t*z*o+2*(t*z*o*u) := by grind only
private theorem combine (t z o e : R) (ht : 4*t^2 = 4*t) (he : 4*e^2=4)
    (ho : o=e^2+z*o^2) : 4*(t*z*o+(t*z*o)^2)=4*t*z := by
  calc
    _ = 4*t*z*(e^2+z*o^2)+(4*t^2)*(z*o)^2 := by
      conv => rhs; rw [← ho]
      clear ho ht he
      grind only
    _ = t*z*(4*e^2)+4*t*(z*o)^2+(4*t^2)*(z*o)^2 := by clear ho ht he; grind only
    _ = _ := by rw [ht,he]; clear ht he ho; grind only

private theorem wipe (w : R) : (1+4*w)-1=4*w := by grind only
private theorem plus_of_sub {a b c : R} (h : a-b=c) : a=b+c := by grind only
private theorem erase_tail (w a : R) : (1+4*w+a)-(1+a)=4*w := by grind only
private theorem four_two (a b : R) : 4*(a+2*b)=4*a := by grind only
private theorem four_four (a : R) : 4*(1+4*a)=4 := by grind only

/-- Algebra in characteristic eight behind the odd-subsequence congruence.
The element b is the inverse of a series with constant coefficient one.
The integer parameter t satisfies t²−t even, encoded by d. -/
theorem odd_series_mod_eight (t z E O C b d : R)
    (idt : t^2 = t + 2*d)
    (he : E = 1 + 2*t*z*E*O)
    (ho : O = E^2 + z*O^2)
    (hc : C = 1 + z*C^2)
    (inv : (1-z*(O+C))*b = 1) : O = C+4*t*z := by
  let U := t*z*E*O
  have eform : E = 1+2*U := he.trans (congrArg (1+·) (normalizeE ..))
  let W := U+U^2
  have esq : E^2 = 1+4*W := (congrArg (·^2) eform).trans (squareE U)
  have hO : O-z*O^2 = E^2 := (congrArg (·-z*O^2) ho).trans (subtract_tail ..)
  have hC : C-z*C^2 = 1 := (congrArg (·-z*C^2) hc).trans (subtract_tail ..)
  have gap : (O-C)*(1-z*(O+C))=4*W := by
    rw [diff_squares,hO,hC,esq]
    exact wipe W
  have gap' : O-C = 4*(W*b) := by
    calc
      O-C = (O-C)*((1-z*(O+C))*b) := by rw [inv, Semiring.mul_one]
      _ = ((O-C)*(1-z*(O+C)))*b := (Semiring.mul_assoc ..).symm
      _ = _ := by rw [gap, Semiring.mul_assoc]
  have rep : O=C+4*(W*b) := plus_of_sub gap'
  have sqeq : O^2=C^2 := (congrArg (·^2) rep).trans (square_mod_eight ..)
  have left : O-C = 4*W := by
    rw [ho,hc,sqeq,esq]
    exact erase_tail W _
  have Uform : U=t*z*O+2*(t*z*O*U) := by
    calc U = t*z*(1+2*U)*O := congrArg (fun e => t*z*e*O) eform
         _ = _ := distribute ..
  have redW : 4*W = 4*(t*z*O+(t*z*O)^2) :=
    (congrArg (fun u => 4*(u+u^2)) Uform).trans (redundant ..)
  have ht4 : 4*t^2=4*t := (congrArg (4*·) idt).trans
    (four_two t d)
  have he4 : 4*E^2=4 := (congrArg (4*·) esq).trans
    (four_four W)
  have hfinal := left.trans (redW.trans (combine t z O E ht4 he4 ho))
  exact plus_of_sub hfinal

private theorem short_geometric (e a : R) (h : e = 1+a*e) (nil : a^3=0) :
    e=1+a+a^2 := by
  have moment : e=(1+a+a^2)+a^3*e := by
    calc
      e = 1+a*e := h
      _ = 1+a*(1+a*e) := congrArg (fun v => 1+a*v) h
      _ = 1+a*(1+a*(1+a*e)) := congrArg (fun v => 1+a*(1+a*v)) h
      _ = _ := by clear h nil; grind only
  rw [nil, Semiring.zero_mul, Semiring.add_zero] at moment
  exact moment

private theorem triple_zero (t z o : R) : (2*t*z*o)^3=0 := by grind only
private theorem normalize_step (t z o e : R) : 2*t*z*e*o = (2*t*z*o)*e := by grind only
private theorem simplify_even (t z c : R) :
    1+(2*t*z*(c+4*t*z))+(2*t*z*(c+4*t*z))^2 =
    1+2*t*z*c+(4*t^2)*z*(z*c^2) := by grind only
private theorem finish_even (t z c : R) :
    1+2*t*z*c+(4*t)*z*(c-1) = 1+(6*t)*z*c-4*t*z := by grind only
private theorem reverse_tail (b : R) : b=(1+b)-1 := by grind only

/-- The matching formula for the even-index series in characteristic eight. -/
theorem even_series_mod_eight (t z E O C b d : R)
    (idt : t^2 = t + 2*d)
    (he : E = 1 + 2*t*z*E*O)
    (ho : O = E^2 + z*O^2)
    (hc : C = 1 + z*C^2)
    (inv : (1-z*(O+C))*b = 1) : E = 1+(6*t)*z*C-4*t*z := by
  have orep := odd_series_mod_eight t z E O C b d idt he ho hc inv
  have ebase := he.trans (congrArg (1+·) (normalize_step t z O E))
  have hgeom := short_geometric E (2*t*z*O) ebase (triple_zero t z O)
  have ht4 : 4*t^2=4*t := (congrArg (4*·) idt).trans (four_two t d)
  have hC : z*C^2=C-1 := (reverse_tail _).trans (congrArg (·-1) hc.symm)
  rw [orep, simplify_even, ht4, hC, finish_even] at hgeom
  exact hgeom

#print axioms odd_series_mod_eight
#print axioms even_series_mod_eight
end GeneralizedParity.ModEight
