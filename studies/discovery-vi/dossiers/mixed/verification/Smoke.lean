import CanonicalMixedDecision
open GovernedDiscovery.MixedCRT

private def exDfa := exceptionDFA 2 4 {1,3}
private def hit (w : List (Fin 2)) := decide (hasValue (exDfa.eval w) 0)

#guard hit [1]
#guard hit [1,0,0]
#guard hit [1,1]
#guard !hit [0,1]
#guard !hit []

-- Reduction only at the distinct primes misses this nonzero residue modulo 12.
example : (6 : ZMod 12) ≠ 0 ∧ (6 : ZMod 2) = 0 ∧ (6 : ZMod 3) = 0 ∧ (6 : ZMod 4) ≠ 0 := by decide
