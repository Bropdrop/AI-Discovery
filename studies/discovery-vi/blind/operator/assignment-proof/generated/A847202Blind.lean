import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A847202_map0_fuss_3_mod_8 (U : PowerSeries (ZMod 8))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 3, 3, 1], [], [], [], [16]] : List (List (ZMod 8)))) 4 U) :
    U = solution (ofList ([1, 3, 3, 1] : List (ZMod 8))) :=
  certify_equal ([[1, 3, 3, 1], [], [], [], [16]] : List (List (ZMod 8))) ([1, 3, 3, 1] : List (ZMod 8)) 4 U hU (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
