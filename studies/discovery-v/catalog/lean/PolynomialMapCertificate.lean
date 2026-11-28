import PointedPolynomialExistence

namespace GovernedDiscovery.PolynomialMapCertificate
open GovernedDiscovery.PolynomialRigidity
variable {R : Type*} [CommRing R]

/-- An ascending coefficient list, interpreted as a polynomial by Horner's rule. -/
noncomputable def ofList : List R → Polynomial R
  | [] => 0
  | c :: tail => Polynomial.C c + Polynomial.X * ofList tail

theorem coeff_ofList (a : List R) (i : ℕ) :
    (ofList a).coeff i = a[i]?.getD 0 := by
  induction a generalizing i with
  | nil => simp [ofList]
  | cons c a ih =>
    cases i with
    | zero => simp [ofList]
    | succ i => simp [ofList, Polynomial.coeff_X_mul, ih]

/-- The exact witness for two canonically constructed solutions over the coefficient ring. -/
theorem certify_difference (a b : List R) (j : ℕ) (c : R)
    (hOne : b[0]?.getD 0 = 1)
    (hprefix : ∀ i : Fin j, a[i.val]?.getD 0 = b[i.val]?.getD 0)
    (hdelta : a[j]?.getD 0 - b[j]?.getD 0 = c) :
    (∀ i ≤ j, PowerSeries.coeff i (solution (ofList a)) =
      PowerSeries.coeff i (solution (ofList b))) ∧
    PowerSeries.coeff (j+1) (solution (ofList a)) -
      PowerSeries.coeff (j+1) (solution (ofList b)) = c := by
  have hp (i : ℕ) (hi : i < j) : (ofList a).coeff i = (ofList b).coeff i := by
    simpa only [coeff_ofList] using hprefix ⟨i,hi⟩
  have h := first_discrepancy (solution_equation (ofList a)) (solution_equation (ofList b))
    (by simpa only [coeff_ofList] using hOne) j hp
  exact ⟨h.1,h.2.trans (by simpa only [coeff_ofList] using hdelta)⟩

end GovernedDiscovery.PolynomialMapCertificate
