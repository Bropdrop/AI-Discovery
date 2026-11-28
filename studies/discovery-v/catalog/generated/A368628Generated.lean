import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A368628_map0_fuss_2_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 2 1 (by decide) (by decide)

theorem A368628_map0_fuss_2_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 6, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 7 U - PowerSeries.coeff 7 (solution (ofList ([1, 2, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 2, 1] : List (ZMod 3)) 4 U hU (by decide) 6 1 (by decide) (by decide)

theorem A368628_map0_fuss_2_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 2, 1] : List (ZMod 4)) 4 U hU (by decide) 2 1 (by decide) (by decide)

theorem A368628_map0_fuss_2_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1] : List (ZMod 5)))) = 4 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 2, 1] : List (ZMod 5)) 4 U hU (by decide) 2 4 (by decide) (by decide)

theorem A368628_map0_fuss_2_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1] : List (ZMod 8)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 2, 1] : List (ZMod 8)) 4 U hU (by decide) 2 1 (by decide) (by decide)

theorem A368628_map0_fuss_2_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 4, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 5 U - PowerSeries.coeff 5 (solution (ofList ([1, 2, 1] : List (ZMod 9)))) = 6 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 2, 1] : List (ZMod 9)) 4 U hU (by decide) 4 6 (by decide) (by decide)

theorem A368628_map0_fuss_3_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 1, 1, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 1, 1, 1] : List (ZMod 2)) 4 U hU (by decide) 1 1 (by decide) (by decide)

theorem A368628_map0_fuss_3_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_fuss_3_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 4)))) = 3 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 3, 3, 1] : List (ZMod 4)) 4 U hU (by decide) 1 3 (by decide) (by decide)

theorem A368628_map0_fuss_3_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 5)))) = 4 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 3, 3, 1] : List (ZMod 5)) 4 U hU (by decide) 1 4 (by decide) (by decide)

theorem A368628_map0_fuss_3_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 8)))) = 7 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 3, 3, 1] : List (ZMod 8)) 4 U hU (by decide) 1 7 (by decide) (by decide)

theorem A368628_map0_fuss_3_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = 8 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 3, 3, 1] : List (ZMod 9)) 4 U hU (by decide) 1 8 (by decide) (by decide)

theorem A368628_map0_fuss_4_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    U = solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))) :=
  certify_equal ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) (by decide)

theorem A368628_map0_fuss_4_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 1, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 1, 0, 1, 1] : List (ZMod 3)) 4 U hU (by decide) 1 1 (by decide) (by decide)

theorem A368628_map0_fuss_4_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 2, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_fuss_4_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 4, 1, 4, 1] : List (ZMod 5)))) = 3 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 4, 1, 4, 1] : List (ZMod 5)) 4 U hU (by decide) 1 3 (by decide) (by decide)

theorem A368628_map0_fuss_4_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 8)))) = 6 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 4, 6, 4, 1] : List (ZMod 8)) 4 U hU (by decide) 1 6 (by decide) (by decide)

theorem A368628_map0_fuss_4_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 4, 6, 4, 1] : List (ZMod 9)))) = 7 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 4, 6, 4, 1] : List (ZMod 9)) 4 U hU (by decide) 1 7 (by decide) (by decide)

theorem A368628_map0_fuss_5_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 0, 1, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 1, 0, 0, 1, 1] : List (ZMod 2)) 4 U hU (by decide) 1 1 (by decide) (by decide)

theorem A368628_map0_fuss_5_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 3, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 U - PowerSeries.coeff 4 (solution (ofList ([1, 2, 1, 1, 2, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 2, 1, 1, 2, 1] : List (ZMod 3)) 4 U hU (by decide) 3 2 (by decide) (by decide)

theorem A368628_map0_fuss_5_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 1, 2, 2, 1, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 1, 2, 2, 1, 1] : List (ZMod 4)) 4 U hU (by decide) 1 1 (by decide) (by decide)

theorem A368628_map0_fuss_5_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_fuss_5_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 5, 2, 2, 5, 1] : List (ZMod 8)))) = 5 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 5, 2, 2, 5, 1] : List (ZMod 8)) 4 U hU (by decide) 1 5 (by decide) (by decide)

theorem A368628_map0_fuss_5_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 5, 1, 1, 5, 1] : List (ZMod 9)))) = 6 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 5, 1, 1, 5, 1] : List (ZMod 9)) 4 U hU (by decide) 1 6 (by decide) (by decide)

theorem A368628_map0_fuss_7_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 1, 1, 1, 1, 1, 1, 1] : List (ZMod 2)) 4 U hU (by decide) 1 1 (by decide) (by decide)

theorem A368628_map0_fuss_7_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 1, 0, 2, 2, 0, 1, 1] : List (ZMod 3)) 4 U hU (by decide) 1 1 (by decide) (by decide)

theorem A368628_map0_fuss_7_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)))) = 3 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 3, 1, 3, 3, 1, 3, 1] : List (ZMod 4)) 4 U hU (by decide) 1 3 (by decide) (by decide)

theorem A368628_map0_fuss_7_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)))) = 4 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 4 U hU (by decide) 2 4 (by decide) (by decide)

theorem A368628_map0_fuss_7_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)))) = 3 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 7, 5, 3, 3, 5, 7, 1] : List (ZMod 8)) 4 U hU (by decide) 1 3 (by decide) (by decide)

theorem A368628_map0_fuss_7_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)))) = 4 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 7, 3, 8, 8, 3, 7, 1] : List (ZMod 9)) 4 U hU (by decide) 1 4 (by decide) (by decide)

theorem A368628_map0_fuss_8_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 4, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 U - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 4 1 (by decide) (by decide)

theorem A368628_map0_fuss_8_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 3, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 U - PowerSeries.coeff 4 (solution (ofList ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 2, 1, 2, 1, 2, 1, 2, 1] : List (ZMod 3)) 4 U hU (by decide) 3 1 (by decide) (by decide)

theorem A368628_map0_fuss_8_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 0, 0, 2, 0, 0, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_fuss_8_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)))) = 4 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 3, 3, 1, 0, 1, 3, 3, 1] : List (ZMod 5)) 4 U hU (by decide) 1 4 (by decide) (by decide)

theorem A368628_map0_fuss_8_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 4, 0, 6, 0, 4, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_fuss_8_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)))) = 3 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 8, 1, 2, 7, 2, 1, 8, 1] : List (ZMod 9)) 4 U hU (by decide) 1 3 (by decide) (by decide)

theorem A368628_map0_shifted_2_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 2 1 (by decide) (by decide)

theorem A368628_map0_shifted_2_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_2_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_2_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_2_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_2_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 1] : List (ZMod 9)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 0, 1] : List (ZMod 9)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_3_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 3, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 4 U - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 3 1 (by decide) (by decide)

theorem A368628_map0_shifted_3_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_3_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_3_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_3_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_3_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 1] : List (ZMod 9)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 0, 0, 1] : List (ZMod 9)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_4_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    U = solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 2))) :=
  certify_equal ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) (by decide)

theorem A368628_map0_shifted_4_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 0, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_4_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 0, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_4_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 0, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_4_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 0, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_4_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 9)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 0, 0, 0, 1] : List (ZMod 9)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_5_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 4, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 U - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 4 1 (by decide) (by decide)

theorem A368628_map0_shifted_5_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 0, 0, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_5_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 0, 0, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_5_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_5_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_5_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_7_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 4, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 U - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 4 1 (by decide) (by decide)

theorem A368628_map0_shifted_7_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_7_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_7_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_7_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_7_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_8_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2)))) 4 U) :
    (∀ i ≤ 4, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2))))) ∧
    PowerSeries.coeff 5 U - PowerSeries.coeff 5 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)))) = 1 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 2))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 2)) 4 U hU (by decide) 4 1 (by decide) (by decide)

theorem A368628_map0_shifted_8_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 3))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 3)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_8_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 4))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 4)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_8_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 5))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 5)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_8_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 4 U hU (by decide) 1 2 (by decide) (by decide)

theorem A368628_map0_shifted_8_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9)))) 4 U) :
    (∀ i ≤ 1, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 2 U - PowerSeries.coeff 2 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)))) = 2 :=
  certify_first ([[1, -2, 10, 0, 1], [4, 3, -8, -6, -4, -4], [5, 20, 32, 32, 29, 20, 6], [2, 10, 16, 0, -30, -38, -20, -4], [2, 16, 56, 112, 140, 112, 56, 16, 2]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 9)) 4 U hU (by decide) 1 2 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
