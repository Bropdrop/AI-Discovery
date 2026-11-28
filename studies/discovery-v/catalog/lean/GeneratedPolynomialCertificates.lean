import A363560Source

namespace GovernedDiscovery.GeneratedPolynomialCertificates
open GovernedDiscovery.PolynomialRigidity GovernedDiscovery.PolynomialMapCertificate

theorem A001764_fuss_3_mod_8 : solution (ofList ([1, 3, 3, 1] : List (ZMod 8))) = solution (ofList ([1, 3, 3, 1] : List (ZMod 8))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 8)) = ([1, 3, 3, 1] : List (ZMod 8)) := by decide
  rw [h]

theorem A002293_shifted_4_mod_2 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2))) = solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 2)) = ([1, 0, 0, 0, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A002294_fuss_5_mod_5 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5))) = solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) = ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) := by decide
  rw [h]

theorem A006318_fuss_2_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 8)) ([1, 2, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 4)) ([1, 2, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_3_mod_2 : solution (ofList ([1, 2, 2, 1] : List (ZMod 2))) = solution (ofList ([1, 0, 0, 1] : List (ZMod 2))) := by
  have h : ([1, 2, 2, 1] : List (ZMod 2)) = ([1, 0, 0, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A363560_fuss_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A363560_shifted_7_mod_3 : solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3))) = solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))) := by
  have h : ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) = ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A363560_shifted_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

/-- A generated all-coefficient identity tied directly to the cubic defining equation. -/
theorem A363560_original_mod_three (A : PowerSeries ℤ) (h0 : A.constantCoeff = 1)
    (hA : A^3 = 1 + PowerSeries.X*(A+A^2+A^9)) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) A - 1 =
      solution (ofList ([1,0,0,0,0,0,0,1] : List (ZMod 3))) :=
  (GovernedDiscovery.A363560.original_to_integral_list A h0 hA).trans A363560_shifted_7_mod_3
#print axioms A363560_original_mod_three

end GovernedDiscovery.GeneratedPolynomialCertificates
