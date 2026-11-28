import A363560Source

namespace GovernedDiscovery.GeneratedPolynomialCertificates
open GovernedDiscovery.PolynomialRigidity GovernedDiscovery.PolynomialMapCertificate

theorem A001764_fuss_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 2)) ([1, 0, 1, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_2_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 3)) ([1, 2, 1, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 4)) ([1, 2, 1, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 5)) ([1, 2, 1, 0] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 8)) ([1, 2, 1, 0] : List (ZMod 8)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 9)) ([1, 2, 1, 0] : List (ZMod 9)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_3_mod_2 : solution (ofList ([1, 3, 3, 1] : List (ZMod 2))) = solution (ofList ([1, 1, 1, 1] : List (ZMod 2))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 2)) = ([1, 1, 1, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A001764_fuss_3_mod_3 : solution (ofList ([1, 3, 3, 1] : List (ZMod 3))) = solution (ofList ([1, 0, 0, 1] : List (ZMod 3))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 3)) = ([1, 0, 0, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A001764_fuss_3_mod_4 : solution (ofList ([1, 3, 3, 1] : List (ZMod 4))) = solution (ofList ([1, 3, 3, 1] : List (ZMod 4))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 4)) = ([1, 3, 3, 1] : List (ZMod 4)) := by decide
  rw [h]

theorem A001764_fuss_3_mod_5 : solution (ofList ([1, 3, 3, 1] : List (ZMod 5))) = solution (ofList ([1, 3, 3, 1] : List (ZMod 5))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 5)) = ([1, 3, 3, 1] : List (ZMod 5)) := by decide
  rw [h]

theorem A001764_fuss_3_mod_8 : solution (ofList ([1, 3, 3, 1] : List (ZMod 8))) = solution (ofList ([1, 3, 3, 1] : List (ZMod 8))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 8)) = ([1, 3, 3, 1] : List (ZMod 8)) := by decide
  rw [h]

theorem A001764_fuss_3_mod_9 : solution (ofList ([1, 3, 3, 1] : List (ZMod 9))) = solution (ofList ([1, 3, 3, 1] : List (ZMod 9))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 9)) = ([1, 3, 3, 1] : List (ZMod 9)) := by decide
  rw [h]

theorem A001764_fuss_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 3)) ([1, 1, 0, 1, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A001764_fuss_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 4)) ([1, 0, 2, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_fuss_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 5)) ([1, 4, 1, 4, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A001764_fuss_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = 7 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 8)) ([1, 4, 6, 4, 1] : List (ZMod 8)) 1 7 (by decide) (by decide) (by decide)

theorem A001764_fuss_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = 8 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 9)) ([1, 4, 6, 4, 1] : List (ZMod 9)) 1 8 (by decide) (by decide) (by decide)

theorem A001764_fuss_5_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 2)) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_5_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 3)) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A001764_fuss_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_fuss_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 8)) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 1 6 (by decide) (by decide) (by decide)

theorem A001764_fuss_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 9)) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 1 7 (by decide) (by decide) (by decide)

theorem A001764_fuss_7_mod_2 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 5 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 4 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A001764_fuss_7_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A001764_fuss_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A001764_fuss_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A001764_fuss_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_8_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_fuss_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_fuss_8_mod_5 :
    (∀ i ≤ 5, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 6 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 6 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 5 4 (by decide) (by decide) (by decide)

theorem A001764_fuss_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_fuss_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A001764_shifted_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 2)) ([1, 0, 1, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_2_mod_3 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1] : List (ZMod 3)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 3)) ([1, 0, 1, 0] : List (ZMod 3)) 2 2 (by decide) (by decide) (by decide)

theorem A001764_shifted_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 4)) ([1, 0, 1, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 5)) ([1, 0, 1, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 8)) ([1, 0, 1, 0] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 9)) ([1, 0, 1, 0] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_3_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 2)) ([1, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_3_mod_3 : solution (ofList ([1, 3, 3, 1] : List (ZMod 3))) = solution (ofList ([1, 0, 0, 1] : List (ZMod 3))) := by
  have h : ([1, 3, 3, 1] : List (ZMod 3)) = ([1, 0, 0, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A001764_shifted_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 4)) ([1, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 5)) ([1, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 8)) ([1, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1] : List (ZMod 9)) ([1, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_4_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 3)) ([1, 0, 0, 0, 1] : List (ZMod 3)) 3 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 4)) ([1, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 5)) ([1, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 8)) ([1, 0, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0] : List (ZMod 9)) ([1, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_5_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_5_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 3 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_7_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_7_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 3 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_8_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 3 1 (by decide) (by decide) (by decide)

theorem A001764_shifted_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A001764_shifted_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A002293_fuss_2_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 2)) ([1, 0, 1, 0, 0] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_2_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 3)) ([1, 2, 1, 0, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 4)) ([1, 2, 1, 0, 0] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 5)) ([1, 2, 1, 0, 0] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 8)) ([1, 2, 1, 0, 0] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 9)) ([1, 2, 1, 0, 0] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_3_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 1, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 2)) ([1, 1, 1, 1, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_3_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 3)) ([1, 0, 0, 1, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 4)) ([1, 3, 3, 1, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 5)) ([1, 3, 3, 1, 0] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 8)) ([1, 3, 3, 1, 0] : List (ZMod 8)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 9)) ([1, 3, 3, 1, 0] : List (ZMod 9)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_4_mod_2 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2))) = solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 2)) = ([1, 0, 0, 0, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A002293_fuss_4_mod_3 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3))) = solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 3)) = ([1, 1, 0, 1, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A002293_fuss_4_mod_4 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4))) = solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 4)) = ([1, 0, 2, 0, 1] : List (ZMod 4)) := by decide
  rw [h]

theorem A002293_fuss_4_mod_5 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5))) = solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 5)) = ([1, 4, 1, 4, 1] : List (ZMod 5)) := by decide
  rw [h]

theorem A002293_fuss_4_mod_8 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))) = solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 8)) = ([1, 4, 6, 4, 1] : List (ZMod 8)) := by decide
  rw [h]

theorem A002293_fuss_4_mod_9 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))) = solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 9)) = ([1, 4, 6, 4, 1] : List (ZMod 9)) := by decide
  rw [h]

theorem A002293_fuss_5_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 2)) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_5_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 3)) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A002293_fuss_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_fuss_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 7 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 8)) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 1 7 (by decide) (by decide) (by decide)

theorem A002293_fuss_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 8 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 9)) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 1 8 (by decide) (by decide) (by decide)

theorem A002293_fuss_7_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_7_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 3 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002293_fuss_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 6 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 1 6 (by decide) (by decide) (by decide)

theorem A002293_fuss_8_mod_2 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_8_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_8_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A002293_fuss_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_fuss_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_fuss_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A002293_shifted_2_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 2)) ([1, 0, 1, 0, 0] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_2_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 3)) ([1, 0, 1, 0, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_2_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 4)) ([1, 0, 1, 0, 0] : List (ZMod 4)) 2 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 5)) ([1, 0, 1, 0, 0] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 8)) ([1, 0, 1, 0, 0] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 9)) ([1, 0, 1, 0, 0] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_3_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 2)) ([1, 0, 0, 1, 0] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_3_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 3)) ([1, 0, 0, 1, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_3_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 4)) ([1, 0, 0, 1, 0] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A002293_shifted_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 5)) ([1, 0, 0, 1, 0] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 8)) ([1, 0, 0, 1, 0] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 9)) ([1, 0, 0, 1, 0] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_4_mod_2 : solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 2))) = solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))) := by
  have h : ([1, 4, 6, 4, 1] : List (ZMod 2)) = ([1, 0, 0, 0, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A002293_shifted_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 3)) ([1, 0, 0, 0, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_4_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 4)) ([1, 0, 0, 0, 1] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A002293_shifted_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 5)) ([1, 0, 0, 0, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 8)) ([1, 0, 0, 0, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1] : List (ZMod 9)) ([1, 0, 0, 0, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_5_mod_2 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_5_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_5_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A002293_shifted_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_7_mod_2 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_7_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A002293_shifted_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_8_mod_2 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_8_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002293_shifted_8_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A002293_shifted_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A002293_shifted_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 4, 6, 4, 1, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A002294_fuss_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 0, 1, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_2_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 2, 1, 0, 0, 0] : List (ZMod 3)) 3 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 2, 1, 0, 0, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A002294_fuss_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) ([1, 2, 1, 0, 0, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A002294_fuss_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 2, 1, 0, 0, 0] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A002294_fuss_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 2, 1, 0, 0, 0] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A002294_fuss_3_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 1, 1, 1, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 1, 1, 1, 0, 0] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_3_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 0, 0, 1, 0, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 3, 3, 1, 0, 0] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) ([1, 3, 3, 1, 0, 0] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 3, 3, 1, 0, 0] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 0] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 3, 3, 1, 0, 0] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 0, 0, 0, 1, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 1, 1, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 1, 0, 1, 1, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 2, 0, 1, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 0, 2, 0, 1, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 1, 4, 1, 0] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) ([1, 4, 1, 4, 1, 0] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 4, 6, 4, 1, 0] : List (ZMod 8)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 4, 6, 4, 1, 0] : List (ZMod 9)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_5_mod_2 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2))) = solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) = ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A002294_fuss_5_mod_3 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3))) = solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) = ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A002294_fuss_5_mod_4 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4))) = solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) = ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) := by decide
  rw [h]

theorem A002294_fuss_5_mod_5 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5))) = solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) = ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) := by decide
  rw [h]

theorem A002294_fuss_5_mod_8 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8))) = solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) = ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) := by decide
  rw [h]

theorem A002294_fuss_5_mod_9 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9))) = solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) = ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) := by decide
  rw [h]

theorem A002294_fuss_7_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A002294_fuss_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 1 6 (by decide) (by decide) (by decide)

theorem A002294_fuss_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 1 7 (by decide) (by decide) (by decide)

theorem A002294_fuss_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_8_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 3 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_fuss_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_fuss_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_fuss_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 6 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 1 6 (by decide) (by decide) (by decide)

theorem A002294_shifted_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 0, 1, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_2_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 0, 1, 0, 0, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_shifted_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 0, 1, 0, 0, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_2_mod_5 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) ([1, 0, 1, 0, 0, 0] : List (ZMod 5)) 2 4 (by decide) (by decide) (by decide)

theorem A002294_shifted_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 0, 1, 0, 0, 0] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 0, 1, 0, 0, 0] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_3_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 0, 0, 1, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_3_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 0, 0, 1, 0, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_shifted_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 0, 0, 1, 0, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_3_mod_5 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) ([1, 0, 0, 1, 0, 0] : List (ZMod 5)) 3 4 (by decide) (by decide) (by decide)

theorem A002294_shifted_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 0, 0, 1, 0, 0] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 0, 0, 1, 0, 0] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 0, 0, 0, 1, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 0, 0, 0, 1, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_shifted_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 0, 0, 0, 1, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_4_mod_5 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5)))) - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) ([1, 0, 0, 0, 1, 0] : List (ZMod 5)) 4 4 (by decide) (by decide) (by decide)

theorem A002294_shifted_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 0, 0, 0, 1, 0] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 0, 0, 0, 1, 0] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_5_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_5_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_shifted_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_5_mod_5 : solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 5))) = solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))) := by
  have h : ([1, 5, 10, 10, 5, 1] : List (ZMod 5)) = ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) := by decide
  rw [h]

theorem A002294_shifted_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_7_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_shifted_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_7_mod_5 :
    (∀ i ≤ 5, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 6 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 6 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 5 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_8_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A002294_shifted_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_8_mod_5 :
    (∀ i ≤ 5, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 6 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 6 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 5 1 (by decide) (by decide) (by decide)

theorem A002294_shifted_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A002294_shifted_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 5, 10, 10, 5, 1, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A006318_fuss_2_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 2)) ([1, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_2_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 3)) ([1, 2, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_2_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 4)) ([1, 2, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_2_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 5)) ([1, 2, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_2_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 8)) ([1, 2, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_2_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 9)) ([1, 2, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_3_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 2)) ([1, 1, 1, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_3_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 3)) ([1, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_3_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 4)) ([1, 3, 3, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_3_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 5)) ([1, 3, 3, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_3_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 8)) ([1, 3, 3, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_3_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 9)) ([1, 3, 3, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_4_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_4_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 3)) ([1, 1, 0, 1, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_4_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 4)) ([1, 0, 2, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_4_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 5)) ([1, 4, 1, 4, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_4_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 8)) ([1, 4, 6, 4, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_4_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 9)) ([1, 4, 6, 4, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_5_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 2)) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_5_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_5_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_5_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_5_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 8)) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_5_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 9)) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_7_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_7_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_7_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_7_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_7_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_7_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_8_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_8_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_8_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_8_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_8_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_fuss_8_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_2_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 2)) ([1, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_2_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 3)) ([1, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_2_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 4)) ([1, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_2_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 5)) ([1, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_2_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 8)) ([1, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_2_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1] : List (ZMod 9)) ([1, 0, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_3_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 2)) ([1, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_3_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 3)) ([1, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_3_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 4)) ([1, 0, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_3_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 5)) ([1, 0, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_3_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 8)) ([1, 0, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_3_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0] : List (ZMod 9)) ([1, 0, 0, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_4_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_4_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_4_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_4_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_4_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_4_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_5_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_5_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_5_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_5_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_5_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_5_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_7_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_7_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_7_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_7_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_7_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_7_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_8_mod_2 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_8_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_8_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_8_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_8_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 0 1 (by decide) (by decide) (by decide)

theorem A006318_shifted_8_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([2, 3, 1, 0, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 2)) ([1, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 3)) ([1, 2, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 4)) ([1, 2, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 5)) ([1, 2, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 8)) ([1, 2, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_fuss_2_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 9)) ([1, 2, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_fuss_3_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 2)) ([1, 1, 1, 1] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_3_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 3)) ([1, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_3_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 4)) ([1, 3, 3, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_fuss_3_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 5)) ([1, 3, 3, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_fuss_3_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 8)) ([1, 3, 3, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_fuss_3_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 9)) ([1, 3, 3, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_fuss_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_4_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 3)) ([1, 1, 0, 1, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_4_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 4)) ([1, 0, 2, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_fuss_4_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 5)) ([1, 4, 1, 4, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_fuss_4_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 8)) ([1, 4, 6, 4, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_fuss_4_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 9)) ([1, 4, 6, 4, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_fuss_5_mod_2 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 5 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 2)) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 4 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_5_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_5_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_fuss_5_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_fuss_5_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 8)) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_fuss_5_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 9)) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_fuss_7_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_7_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_7_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_fuss_7_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_fuss_7_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_fuss_7_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_fuss_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_8_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_fuss_8_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_fuss_8_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_fuss_8_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_fuss_8_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_shifted_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 2)) ([1, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_2_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 3)) ([1, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_2_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 4)) ([1, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_shifted_2_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 5)) ([1, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_shifted_2_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 8)) ([1, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_shifted_2_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2] : List (ZMod 9)) ([1, 0, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_shifted_3_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 2)) ([1, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_3_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 3)) ([1, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_3_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 4)) ([1, 0, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_shifted_3_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 5)) ([1, 0, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_shifted_3_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 8)) ([1, 0, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_shifted_3_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0] : List (ZMod 9)) ([1, 0, 0, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_shifted_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_4_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_4_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_shifted_4_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_shifted_4_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_shifted_4_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_shifted_5_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_5_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_5_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_shifted_5_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_shifted_5_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_shifted_5_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_shifted_7_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_7_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_7_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_shifted_7_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_shifted_7_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_shifted_7_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A080243_shifted_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_8_mod_3 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 0 1 (by decide) (by decide) (by decide)

theorem A080243_shifted_8_mod_4 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 0 2 (by decide) (by decide) (by decide)

theorem A080243_shifted_8_mod_5 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 0 3 (by decide) (by decide) (by decide)

theorem A080243_shifted_8_mod_8 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 0 6 (by decide) (by decide) (by decide)

theorem A080243_shifted_8_mod_9 :
    (∀ i ≤ 0, PowerSeries.coeff i (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 (solution (ofList ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([-1, -3, -2, 0, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 0 7 (by decide) (by decide) (by decide)

theorem A106228_fuss_2_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 2)) ([1, 0, 1, 0] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_2_mod_3 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 3)) ([1, 2, 1, 0] : List (ZMod 3)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_2_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 4)) ([1, 2, 1, 0] : List (ZMod 4)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_2_mod_5 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 5)) ([1, 2, 1, 0] : List (ZMod 5)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_2_mod_8 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 8)) ([1, 2, 1, 0] : List (ZMod 8)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_2_mod_9 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 9)) ([1, 2, 1, 0] : List (ZMod 9)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_3_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 2)) ([1, 1, 1, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_3_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 3)) ([1, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_fuss_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 4)) ([1, 3, 3, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A106228_fuss_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 5)) ([1, 3, 3, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A106228_fuss_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = 7 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 8)) ([1, 3, 3, 1] : List (ZMod 8)) 1 7 (by decide) (by decide) (by decide)

theorem A106228_fuss_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = 8 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 9)) ([1, 3, 3, 1] : List (ZMod 9)) 1 8 (by decide) (by decide) (by decide)

theorem A106228_fuss_4_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 3)) ([1, 1, 0, 1, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 4)) ([1, 0, 2, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_fuss_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 5)) ([1, 4, 1, 4, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A106228_fuss_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 8)) ([1, 4, 6, 4, 1] : List (ZMod 8)) 1 6 (by decide) (by decide) (by decide)

theorem A106228_fuss_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 9)) ([1, 4, 6, 4, 1] : List (ZMod 9)) 1 7 (by decide) (by decide) (by decide)

theorem A106228_fuss_5_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 2)) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_5_mod_3 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 3)) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_fuss_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 5 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 8)) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 1 5 (by decide) (by decide) (by decide)

theorem A106228_fuss_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 6 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 9)) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 1 6 (by decide) (by decide) (by decide)

theorem A106228_fuss_7_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A106228_fuss_7_mod_5 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A106228_fuss_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A106228_fuss_8_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_8_mod_3 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_fuss_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_fuss_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A106228_fuss_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_fuss_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A106228_shifted_2_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 2, 2, 1] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 2)) ([1, 0, 1, 0] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A106228_shifted_2_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 3)) ([1, 0, 1, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 4)) ([1, 0, 1, 0] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 5)) ([1, 0, 1, 0] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 8)) ([1, 0, 1, 0] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 9)) ([1, 0, 1, 0] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_3_mod_2 : solution (ofList ([1, 2, 2, 1] : List (ZMod 2))) = solution (ofList ([1, 0, 0, 1] : List (ZMod 2))) := by
  have h : ([1, 2, 2, 1] : List (ZMod 2)) = ([1, 0, 0, 1] : List (ZMod 2)) := by decide
  rw [h]

theorem A106228_shifted_3_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 3)) ([1, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 4)) ([1, 0, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 5)) ([1, 0, 0, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 8)) ([1, 0, 0, 1] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1] : List (ZMod 9)) ([1, 0, 0, 1] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_4_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A106228_shifted_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 3)) ([1, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 4)) ([1, 0, 0, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 5)) ([1, 0, 0, 0, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 8)) ([1, 0, 0, 0, 1] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0] : List (ZMod 9)) ([1, 0, 0, 0, 1] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_5_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A106228_shifted_5_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_7_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A106228_shifted_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_8_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A106228_shifted_8_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 2 (by decide) (by decide) (by decide)

theorem A106228_shifted_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 2 := by
  exact certify_difference ([1, 2, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 2 (by decide) (by decide) (by decide)

theorem A363560_fuss_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_2_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 2, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_3_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 0, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 1, 1, 1, 0, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 1, 1, 1, 0, 0, 0, 0] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_3_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 3)) 3 2 (by decide) (by decide) (by decide)

theorem A363560_fuss_3_mod_4 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 4)) 2 2 (by decide) (by decide) (by decide)

theorem A363560_fuss_3_mod_5 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 5)) 2 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_3_mod_8 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 8)) 2 6 (by decide) (by decide) (by decide)

theorem A363560_fuss_3_mod_9 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)))) = 6 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 3, 3, 1, 0, 0, 0, 0] : List (ZMod 9)) 2 6 (by decide) (by decide) (by decide)

theorem A363560_fuss_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_4_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 1, 1, 0, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 1, 0, 1, 1, 0, 0, 0] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A363560_fuss_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 2, 0, 1, 0, 0, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 0, 2, 0, 1, 0, 0, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_fuss_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 1, 4, 1, 0, 0, 0] : List (ZMod 5)))) = 4 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 4, 1, 4, 1, 0, 0, 0] : List (ZMod 5)) 1 4 (by decide) (by decide) (by decide)

theorem A363560_fuss_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)))) = 7 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 8)) 1 7 (by decide) (by decide) (by decide)

theorem A363560_fuss_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)))) = 8 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 4, 6, 4, 1, 0, 0, 0] : List (ZMod 9)) 1 8 (by decide) (by decide) (by decide)

theorem A363560_fuss_5_mod_2 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 3 (solution (ofList ([1, 1, 0, 0, 1, 1, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 1, 0, 0, 1, 1, 0, 0] : List (ZMod 2)) 2 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_5_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 1, 2, 1, 0, 0] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 2, 1, 1, 2, 1, 0, 0] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 2, 2, 1, 1, 0, 0] : List (ZMod 4)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 1, 2, 2, 1, 1, 0, 0] : List (ZMod 4)) 1 2 (by decide) (by decide) (by decide)

theorem A363560_fuss_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_fuss_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 2, 2, 5, 1, 0, 0] : List (ZMod 8)))) = 6 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 5, 2, 2, 5, 1, 0, 0] : List (ZMod 8)) 1 6 (by decide) (by decide) (by decide)

theorem A363560_fuss_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 5, 1, 1, 5, 1, 0, 0] : List (ZMod 9)))) = 7 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 5, 1, 1, 5, 1, 0, 0] : List (ZMod 9)) 1 7 (by decide) (by decide) (by decide)

theorem A363560_fuss_7_mod_2 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 4 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 3 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_7_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 1 2 (by decide) (by decide) (by decide)

theorem A363560_fuss_7_mod_4 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 4 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 3 3 (by decide) (by decide) (by decide)

theorem A363560_fuss_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 4 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 1 4 (by decide) (by decide) (by decide)

theorem A363560_fuss_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 5 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 1 5 (by decide) (by decide) (by decide)

theorem A363560_fuss_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_8_mod_3 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 2 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 3)) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 4)) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_fuss_8_mod_5 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 3 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 5)) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 2 1 (by decide) (by decide) (by decide)

theorem A363560_fuss_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 8)) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_fuss_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 4 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 9)) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 1 4 (by decide) (by decide) (by decide)

theorem A363560_shifted_2_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_2_mod_3 :
    (∀ i ≤ 2, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 3 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 3)) 2 2 (by decide) (by decide) (by decide)

theorem A363560_shifted_2_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_2_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_2_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_2_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 0, 1, 0, 0, 0, 0, 0] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_3_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_3_mod_3 :
    (∀ i ≤ 3, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 3)) 3 2 (by decide) (by decide) (by decide)

theorem A363560_shifted_3_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_3_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_3_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_3_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 0, 0, 1, 0, 0, 0, 0] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_4_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_4_mod_3 :
    (∀ i ≤ 4, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 5 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 3)) 4 2 (by decide) (by decide) (by decide)

theorem A363560_shifted_4_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_4_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_4_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_4_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 0, 0, 0, 1, 0, 0, 0] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_5_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_5_mod_3 :
    (∀ i ≤ 5, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 3))))) ∧
    PowerSeries.coeff 6 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)))) - PowerSeries.coeff 6 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 3)))) = 2 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 3)) 5 2 (by decide) (by decide) (by decide)

theorem A363560_shifted_5_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_5_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_5_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_5_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 0, 0, 0, 0, 1, 0, 0] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_7_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_7_mod_3 : solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3))) = solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))) := by
  have h : ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 3)) = ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) := by decide
  rw [h]

theorem A363560_shifted_7_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_7_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_7_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_7_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_8_mod_2 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 2)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 2)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 2)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 1 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_8_mod_3 :
    (∀ i ≤ 7, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 3)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 8 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 3)))) - PowerSeries.coeff 8 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 3)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 7 1 (by decide) (by decide) (by decide)

theorem A363560_shifted_8_mod_4 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 4)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 4)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 4)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_8_mod_5 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 5)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 5)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 5)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_8_mod_8 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 8)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 8)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 8)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 1 3 (by decide) (by decide) (by decide)

theorem A363560_shifted_8_mod_9 :
    (∀ i ≤ 1, PowerSeries.coeff i (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 9)))) = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 (solution (ofList ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 9)))) - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 3 := by
  exact certify_difference ([1, 3, 9, 18, 21, 15, 6, 1, 0] : List (ZMod 9)) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 1 3 (by decide) (by decide) (by decide)

/-- A generated all-coefficient identity tied directly to the cubic defining equation. -/
theorem A363560_original_mod_three (A : PowerSeries ℤ) (h0 : A.constantCoeff = 1)
    (hA : A^3 = 1 + PowerSeries.X*(A+A^2+A^9)) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) A - 1 =
      solution (ofList ([1,0,0,0,0,0,0,1] : List (ZMod 3))) :=
  (GovernedDiscovery.A363560.original_to_integral_list A h0 hA).trans A363560_shifted_7_mod_3
#print axioms A363560_original_mod_three

end GovernedDiscovery.GeneratedPolynomialCertificates
