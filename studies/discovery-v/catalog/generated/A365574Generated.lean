import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A365574_map0_fuss_2_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_2_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 2, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_2_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 2, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_2_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 2, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_2_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 2, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_2_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 2, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_3_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 1, 1, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 1, 1, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_3_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_3_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 3, 3, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_3_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 3, 3, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_3_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 3, 3, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_3_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 3, 3, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_4_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_4_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 1, 0, 1, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_4_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 2, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_4_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 4, 1, 4, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_4_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 4, 6, 4, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_4_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 4, 6, 4, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_5_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_5_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_5_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_5_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_5_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_5_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_7_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_7_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_7_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_7_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_7_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_7_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_8_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_8_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_8_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_8_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_8_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_fuss_8_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_2_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_2_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_2_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_2_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_2_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_2_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 0, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_3_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_3_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_3_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_3_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_3_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_3_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 0, 0, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_4_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_4_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_4_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 0, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_4_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 0, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_4_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 0, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_4_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 0, 0, 0, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_5_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_5_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_5_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_5_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_5_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_5_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_7_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_7_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_7_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_7_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_7_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_7_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_8_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_8_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 3))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_8_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 4))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_8_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_8_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 3 U hU (by decide) 0 1 (by decide) (by decide)

theorem A365574_map0_shifted_8_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9)))) 3 U) :
    (∀ i ≤ 0, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 1 U - PowerSeries.coeff 1 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 1 :=
  certify_first ([[2, 2], [-1, 0, 3, 2], [-2, -4, 0, 4, 2], [4, 16, 24, 16, 4]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 3 U hU (by decide) 0 1 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
