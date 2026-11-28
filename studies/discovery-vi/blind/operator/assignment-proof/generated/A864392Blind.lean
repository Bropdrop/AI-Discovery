import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A864392_map0_fuss_2_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 2, 1], [], [-2]] : List (List (ZMod 5)))) 2 U) :
    (∀ i ≤ 2, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList ([1, 2, 1] : List (ZMod 5))))) ∧
    PowerSeries.coeff 3 U - PowerSeries.coeff 3 (solution (ofList ([1, 2, 1] : List (ZMod 5)))) = 3 :=
  certify_first ([[1, 2, 1], [], [-2]] : List (List (ZMod 5))) ([1, 2, 1] : List (ZMod 5)) 2 U hU (by decide) 2 3 (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
