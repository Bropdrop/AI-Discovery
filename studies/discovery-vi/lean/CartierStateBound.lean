import FiniteCartierMachine

/-! A closed-form upper bound on the number of numerator states available
to the rational-diagonal machine. The reachable portion can be smaller. -/

namespace GovernedDiscovery.MultivariateCartier
open GovernedDiscovery.FinitePolynomialBox

theorem box_state_card_le (q b : ℕ) [NeZero q] :
    Nat.card (BoxState (ZMod q) b) ≤ q^((b+1)^2) := by
  calc Nat.card (BoxState (ZMod q) b)
    ≤ Nat.card ((Fin 2 → Fin (b+1)) → ZMod q) :=
        Nat.card_le_card_of_injective _ (coefficientTable_injective (R := ZMod q) (b := b))
    _ = q^((b+1)^2) := by simp [Nat.card_eq_fintype_card]

#print axioms box_state_card_le
end GovernedDiscovery.MultivariateCartier
