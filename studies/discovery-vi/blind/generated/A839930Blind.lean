import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A839930_map0_fuss_4_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 4, 6, 4, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [-10]] : List (List (ZMod 4)))) 56 U) :
    (∀ i ≤ 56, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4))))) ∧
    PowerSeries.coeff 57 U - PowerSeries.coeff 57 (solution (ofList ([1, 0, 2, 0, 1] : List (ZMod 4)))) = 2 :=
  certify_first ([[1, 4, 6, 4, 1], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [-10]] : List (List (ZMod 4))) ([1, 0, 2, 0, 1] : List (ZMod 4)) 56 U hU (by decide) 56 2 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
