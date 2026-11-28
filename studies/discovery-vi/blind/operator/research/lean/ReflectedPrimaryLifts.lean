import ReflectedCentralResidues
import ReflectedExistence

namespace GovernedDiscovery.ReflectedSquareZero
open PowerSeries GovernedDiscovery.ReflectedSource

/-- One specification includes both coefficient classes and all positive degrees. -/
def Residues (A : PowerSeries ℤ) (b : ℕ) : Prop :=
    coeff 0 A=1 ∧ coeff 1 A=1 ∧ ∀ n : ℕ,
    (((coeff (2*n+2) A : ℤ) : ZMod (b^2)) = (b : ZMod (b^2))*catalan n) ∧
    (((coeff (2*(n+1)+1) A : ℤ) : ZMod (b^2)) =
      (catalan (n+1) : ZMod (b^2)) + (b : ZMod (b^2))*(n+1).centralBinom)

theorem initial {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b) :
    coeff 0 A=1 ∧ coeff 1 A=1 := by
  have he := congrArg (constantCoeff (R := ℤ)) (even_identity hA)
  have ho := congrArg (constantCoeff (R := ℤ)) (odd_identity hA)
  simp at he ho
  unfold Relation at hA
  constructor
  · rw [coeff_zero_eq_constantCoeff_apply]
    simpa using congrArg (constantCoeff (R := ℤ)) hA
  · have h := congrArg (coeff (0+1)) hA
    simpa [coeff_one,coeff_zero_eq_constantCoeff_apply,he,ho] using h

theorem square_modulus {A : PowerSeries ℤ} (b : ℕ) (hA : Relation A (b:ℤ)) :
    Residues A b := by
  let f := Int.castRingHom (ZMod (b^2))
  have hz : (f (b:ℤ))^2 = 0 := by
    simp [f, ← Nat.cast_pow]
  refine ⟨(initial hA).1,(initial hA).2,?_⟩
  intro n
  exact ⟨by simpa [f] using positive_even hA f hz n,
    by simpa [f] using positive_odd hA f hz n⟩

theorem a368633_mod36 (A : PowerSeries ℤ)
    (hA : A = 1 + 2*X*A^2-X*(rescale (-1 : ℤ) A)^2) : Residues A 6 :=
  square_modulus 6 (a368633_relation A hA)

theorem a368634_mod16 (A : PowerSeries ℤ)
    (hA : 2*(A-1) = X*(3*A^2-(rescale (-1 : ℤ) A)^2)) : Residues A 4 :=
  square_modulus 4 (a368634_relation A hA)

theorem a369083_mod9 (A : PowerSeries ℤ)
    (hA : 4*(A-1) = X*(5*A^2-(rescale (-1 : ℤ) A)^2)) : Residues A 3 :=
  square_modulus 3 (a369083_relation A hA)

theorem a368635_relation_iff (A : PowerSeries ℤ) :
    Relation A 10 ↔ A=1+3*X*A^2-2*X*(rescale (-1 : ℤ) A)^2 := by
  rw [reflected_parts]
  unfold Relation
  simp only [map_ofNat]
  have hs := sum_parts A
  constructor
  · intro h
    linear_combination h + (3*X*(A+evenPart A+oddPart A))*hs
  · intro h
    linear_combination h - (3*X*(A+evenPart A+oddPart A))*hs

theorem a368635_mod100 (A : PowerSeries ℤ)
    (hA : A=1+3*X*A^2-2*X*(rescale (-1 : ℤ) A)^2) : Residues A 10 :=
  square_modulus 10 ((a368635_relation_iff A).mpr hA)

theorem a368635_existsUnique :
    ∃! A : PowerSeries ℤ, A=1+3*X*A^2-2*X*(rescale (-1 : ℤ) A)^2 := by
  obtain ⟨A,hA,hU⟩ := existsUnique_relation 10
  exact ⟨A,(a368635_relation_iff A).mp hA,fun B hB => hU B ((a368635_relation_iff B).mpr hB)⟩

#print axioms square_modulus
#print axioms a368635_existsUnique
#print axioms a368633_mod36
#print axioms a368634_mod16
#print axioms a369083_mod9
#print axioms a368635_mod100
end GovernedDiscovery.ReflectedSquareZero
