import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A368634_map0_shifted_2_mod_4 (U : PowerSeries (ZMod 4))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 0, -3], [4, 20, 28, 12], [-8, -32, -48, -32, -8]] : List (List (ZMod 4)))) 2 U) :
    U = solution (ofList ([1, 0, 1] : List (ZMod 4))) :=
  certify_equal ([[1, 0, -3], [4, 20, 28, 12], [-8, -32, -48, -32, -8]] : List (List (ZMod 4))) ([1, 0, 1] : List (ZMod 4)) 2 U hU (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
