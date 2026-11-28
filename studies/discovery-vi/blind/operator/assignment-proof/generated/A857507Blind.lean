import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A857507_map0_shifted_4_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 0, 0, 0, 1], [], [], [7]] : List (List (ZMod 3)))) 3 U) :
    (∀ i ≤ 3, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3))))) ∧
    PowerSeries.coeff 4 U - PowerSeries.coeff 4 (solution (ofList ([1, 0, 0, 0, 1] : List (ZMod 3)))) = 1 :=
  certify_first ([[1, 0, 0, 0, 1], [], [], [7]] : List (List (ZMod 3))) ([1, 0, 0, 0, 1] : List (ZMod 3)) 3 U hU (by decide) 3 1 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
