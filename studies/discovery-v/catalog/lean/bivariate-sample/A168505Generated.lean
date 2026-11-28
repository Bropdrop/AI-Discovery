import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A168505_map0_fuss_2_mod_2 (U : PowerSeries (ZMod 2))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 1, 1], [-1, -2, -1]] : List (List (ZMod 2)))) 1 U) :
    U = solution (ofList ([1, 0, 1] : List (ZMod 2))) :=
  certify_equal ([[1, 1, 1], [-1, -2, -1]] : List (List (ZMod 2))) ([1, 0, 1] : List (ZMod 2)) 1 U hU (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
