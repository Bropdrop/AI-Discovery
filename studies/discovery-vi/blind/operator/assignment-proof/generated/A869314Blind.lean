import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A869314_map0_fuss_7_mod_5 (U : PowerSeries (ZMod 5))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 7, 21, 35, 35, 21, 7, 1], [], [10]] : List (List (ZMod 5)))) 2 U) :
    U = solution (ofList ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5))) :=
  certify_equal ([[1, 7, 21, 35, 35, 21, 7, 1], [], [10]] : List (List (ZMod 5))) ([1, 2, 1, 0, 0, 1, 2, 1] : List (ZMod 5)) 2 U hU (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
