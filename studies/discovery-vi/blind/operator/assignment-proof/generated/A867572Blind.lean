import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A867572_map0_fuss_3_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 3, 3, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12]] : List (List (ZMod 9)))) 43 U) :
    (∀ i ≤ 43, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 3, 3, 1] : List (ZMod 9))))) ∧
    PowerSeries.coeff 44 U - PowerSeries.coeff 44 (solution (ofList ([1, 3, 3, 1] : List (ZMod 9)))) = 3 :=
  certify_first ([[1, 3, 3, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [12]] : List (List (ZMod 9))) ([1, 3, 3, 1] : List (ZMod 9)) 43 U hU (by decide) 43 3 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
