import A363560Source
namespace GovernedDiscovery.HeldOutPolynomialCertificates
open GovernedDiscovery.PolynomialRigidity GovernedDiscovery.PolynomialMapCertificate
theorem A826340_map0_shifted_3_mod_8 : solution (ofList ([1, 0, 0, 1] : List (ZMod 8))) = solution (ofList ([1, 0, 0, 1] : List (ZMod 8))) := by
  have h : ([1, 0, 0, 1] : List (ZMod 8)) = ([1, 0, 0, 1] : List (ZMod 8)) := by decide
  rw [h]

theorem A841878_map0_fuss_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 6, 15, 20, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 6, 15, 20, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 2, 2, 1, 1, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 6, 15, 20, 15, 6, 1] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A851950_map0_fuss_4_mod_9 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))) = solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 9)) = ([1, 4, 6, 4, 1] : List (ZMod 9)) := by decide
  rw [h]

theorem A855304_map0_fuss_5_mod_3 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3))) = solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) = ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A858214_map0_fuss_3_mod_5 : solution (ofList ([1, 3, 3, 1] : List (ZMod 5))) = solution (ofList ([1, 3, 3, 1] : List (ZMod 5))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 5)) = ([1, 3, 3, 1] : List (ZMod 5)) := by decide
  rw [h]

theorem A866746_map0_fuss_7_mod_9 : solution (ofList ([1, 7, 21, 35, 35, 21, 7, 1] : List (ZMod 9))) = solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))) := by
  have h : ([1, 7, 21, 35, 35, 21, 7, 1] : List (ZMod 9)) = ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) := by decide
  rw [h]

theorem A874096_map0_shifted_5_mod_9 : solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))) = solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))) := by
  have h : ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) = ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) := by decide
  rw [h]

theorem A889184_map0_shifted_3_mod_8 : solution (ofList ([1, 0, 0, 1] : List (ZMod 8))) = solution (ofList ([1, 0, 0, 1] : List (ZMod 8))) := by
  have h : ([1, 0, 0, 1] : List (ZMod 8)) = ([1, 0, 0, 1] : List (ZMod 8)) := by decide
  rw [h]

end GovernedDiscovery.HeldOutPolynomialCertificates
