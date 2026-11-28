import BivariateMapCertificate
import Mathlib.Data.ZMod.Basic
namespace GovernedDiscovery.GeneratedBivariateCertificates
open GovernedDiscovery.BivariateRigidity GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem A883023_map0_shifted_5_mod_9 (U : PowerSeries (ZMod 9))
    (hU : U = PowerSeries.X*rowValue (rowAt ([[1, 0, 0, 0, 0, 1], [], [], [-27]] : List (List (ZMod 9)))) 3 U) :
    U = solution (ofList ([1, 0, 0, 0, 0, 1] : List (ZMod 9))) :=
  certify_equal ([[1, 0, 0, 0, 0, 1], [], [], [-27]] : List (List (ZMod 9))) ([1, 0, 0, 0, 0, 1] : List (ZMod 9)) 3 U hU (by decide) (by decide)

end GovernedDiscovery.GeneratedBivariateCertificates
