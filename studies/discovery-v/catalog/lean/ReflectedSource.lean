import PolynomialMapCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace GovernedDiscovery.ReflectedSource
open PowerSeries GovernedDiscovery.PolynomialRigidity
open GovernedDiscovery.PolynomialMapCertificate

noncomputable def evenPart (A : PowerSeries ℤ) : PowerSeries ℤ :=
  mk fun n => if Even n then coeff n A else 0

noncomputable def oddPart (A : PowerSeries ℤ) : PowerSeries ℤ := A - evenPart A

theorem sum_parts (A : PowerSeries ℤ) : evenPart A + oddPart A = A := by
  simp [oddPart]

theorem reflected_parts (A : PowerSeries ℤ) :
    rescale (-1 : ℤ) A = evenPart A - oddPart A := by
  ext n
  rcases Nat.even_or_odd n with h|h
  · simp [coeff_rescale, evenPart, oddPart, h, h.neg_one_pow]
  · simp [coeff_rescale, evenPart, oddPart, (Nat.not_even_iff_odd.mpr h), h.neg_one_pow]

theorem reflect_even (A : PowerSeries ℤ) : rescale (-1 : ℤ) (evenPart A) = evenPart A := by
  ext n
  rcases Nat.even_or_odd n with h|h
  · simp [coeff_rescale, evenPart, h, h.neg_one_pow]
  · simp [coeff_rescale, evenPart, (Nat.not_even_iff_odd.mpr h)]

theorem reflect_odd (A : PowerSeries ℤ) : rescale (-1 : ℤ) (oddPart A) = -oddPart A := by
  rw [oddPart, map_sub, reflect_even, reflected_parts]
  simp [oddPart]

def Relation (A : PowerSeries ℤ) (b : ℤ) : Prop :=
  A = 1 + X*((evenPart A)^2+C b*evenPart A*oddPart A+(oddPart A)^2)

theorem even_identity {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b) :
    evenPart A = 1 + X*C b*evenPart A*oddPart A := by
  unfold Relation at hA
  have hr := congrArg (rescale (-1 : ℤ)) hA
  have rc : rescale (-1 : ℤ) (C b) = C b := by
    ext n
    rw [coeff_rescale, coeff_C]
    split_ifs with g
    · simp [g]
    · simp
  simp only [map_add,map_mul,map_one,map_pow,rescale_neg_one_X,reflect_even,reflect_odd,rc] at hr
  rw [reflected_parts] at hr
  apply mul_left_cancel₀ (show C (2 : ℤ) ≠ 0 by
    intro h
    have hh := congrArg (constantCoeff (R := ℤ)) h
    simp only [constantCoeff_C, map_zero] at hh
    omega)
  simp only [map_ofNat]
  linear_combination hA + hr + sum_parts A

theorem shifted_solution {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    {R : Type*} [CommRing R] (f : ℤ →+* R) (hb : f b = 0) :
    map f A - 1 = solution (ofList ([1,0,1] : List R)) := by
  have he := congrArg (map f) (even_identity hA)
  simp only [map_add,map_one,map_mul,map_X,map_C,hb,map_zero,mul_zero,zero_mul,add_zero] at he
  have ho := congrArg (map f) (sum_parts A)
  rw [map_add,he] at ho
  have hc := congrArg (map f) hA
  simp only [map_add,map_one,map_mul,map_X,map_C,hb,map_zero,map_pow,he,zero_mul,
    add_zero,one_pow] at hc
  apply solution_unique
  simp [ofList,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X]
  rw [← ho] at hc ⊢
  linear_combination hc

theorem a368633_relation (A : PowerSeries ℤ)
    (hA : A = 1 + 2*X*A^2-X*(rescale (-1 : ℤ) A)^2) : Relation A 6 := by
  rw [reflected_parts] at hA
  unfold Relation
  simp only [map_ofNat]
  linear_combination hA - (2*X*(A+evenPart A+oddPart A))*(sum_parts A)

theorem a368634_relation (A : PowerSeries ℤ)
    (hA : 2*(A-1) = X*(3*A^2-(rescale (-1 : ℤ) A)^2)) : Relation A 4 := by
  rw [reflected_parts] at hA
  unfold Relation
  apply mul_left_cancel₀ (show C (2 : ℤ) ≠ 0 by
    intro h
    have hh := congrArg (constantCoeff (R := ℤ)) h
    simp only [constantCoeff_C, map_zero] at hh
    omega)
  simp only [map_ofNat]
  linear_combination hA - (3*X*(A+evenPart A+oddPart A))*(sum_parts A)

theorem a369083_relation (A : PowerSeries ℤ)
    (hA : 4*(A-1) = X*(5*A^2-(rescale (-1 : ℤ) A)^2)) : Relation A 3 := by
  rw [reflected_parts] at hA
  unfold Relation
  apply mul_left_cancel₀ (show C (4 : ℤ) ≠ 0 by
    intro h
    have hh := congrArg (constantCoeff (R := ℤ)) h
    simp only [constantCoeff_C, map_zero] at hh
    omega)
  simp only [map_ofNat]
  linear_combination hA - (5*X*(A+evenPart A+oddPart A))*(sum_parts A)

theorem ordinary_equation {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    {R : Type*} [CommRing R] (f : ℤ →+* R) (hb : f b = 2) :
    map f A = 1 + X*(map f A)^2 := by
  have hc := congrArg (map f) hA
  simp only [map_add,map_one,map_mul,map_X,map_C,hb,map_ofNat,map_pow] at hc
  have ho := congrArg (map f) (sum_parts A)
  rw [map_add] at ho
  conv_rhs => rw [← ho]
  linear_combination hc

theorem a368633_mod_four (A : PowerSeries ℤ)
    (hA : A = 1 + 2*X*A^2-X*(rescale (-1 : ℤ) A)^2) :
    let B := map (Int.castRingHom (ZMod 4)) A
    B = 1 + X*B^2 :=
  ordinary_equation (a368633_relation A hA) _ (by decide)

theorem a368633_mod_six (A : PowerSeries ℤ)
    (hA : A = 1 + 2*X*A^2-X*(rescale (-1 : ℤ) A)^2) :
    map (Int.castRingHom (ZMod 6)) A - 1 = solution (ofList ([1,0,1] : List (ZMod 6))) :=
  shifted_solution (a368633_relation A hA) _ (by decide)

theorem a368634_mod_four (A : PowerSeries ℤ)
    (hA : 2*(A-1) = X*(3*A^2-(rescale (-1 : ℤ) A)^2)) :
    map (Int.castRingHom (ZMod 4)) A - 1 = solution (ofList ([1,0,1] : List (ZMod 4))) :=
  shifted_solution (a368634_relation A hA) _ (by decide)

theorem a369083_mod_three (A : PowerSeries ℤ)
    (hA : 4*(A-1) = X*(5*A^2-(rescale (-1 : ℤ) A)^2)) :
    map (Int.castRingHom (ZMod 3)) A - 1 = solution (ofList ([1,0,1] : List (ZMod 3))) :=
  shifted_solution (a369083_relation A hA) _ (by decide)

#print axioms a368633_mod_four
#print axioms a368633_mod_six
#print axioms a368634_mod_four
#print axioms a369083_mod_three
end GovernedDiscovery.ReflectedSource
