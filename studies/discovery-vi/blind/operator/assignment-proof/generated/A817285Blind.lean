import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A817285_map0_shifted_7_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6]] : List (List (ZMod 8)))) 30 U) :
    (∀ i ≤ 30, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8))))) ∧
    PowerSeries.coeff 31 U - PowerSeries.coeff 31 (solution (ofList ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)))) = 6 :=
  certify_first ([[1, 0, 0, 0, 0, 0, 0, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [6]] : List (List (ZMod 8))) ([1, 0, 0, 0, 0, 0, 0, 1] : List (ZMod 8)) 30 U hU (by decide) 30 6 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
