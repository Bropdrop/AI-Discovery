import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A369083_map0_shifted_2_mod_3 (U : PowerSeries (ZMod 3))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 0, -5], [3, 21, 33, 15], [-9, -36, -54, -36, -9]] : List (List (ZMod 3)))) 2 U) :
    U = solution (ofList ([1, 0, 1] : List (ZMod 3))) :=
  certify_equal ([[1, 0, -5], [3, 21, 33, 15], [-9, -36, -54, -36, -9]] : List (List (ZMod 3))) ([1, 0, 1] : List (ZMod 3)) 2 U hU (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
