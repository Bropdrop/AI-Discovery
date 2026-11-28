import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A119370_map0_fuss_2_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 2, 1], [0, 1, 1]] : List (List (ZMod 4)))) 1 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1] : List (ZMod 4)))) = 1 :=
  certify_first ([[1, 2, 1], [0, 1, 1]] : List (List (ZMod 4))) ([1, 2, 1] : List (ZMod 4)) 1 U hU (by decide) 2 1 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
