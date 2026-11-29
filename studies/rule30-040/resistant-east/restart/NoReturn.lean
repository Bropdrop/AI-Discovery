import Ruliology.CellularAutomata.Rule30GateTrap

namespace Rule30Submission.NoReturn
open Ruliology.CellularAutomata Rule30GateTrap Rule30PeriodTwoSideways

/-- The ordering is nearest to farthest from the driven center. -/
def anchor : List Bool := [true,true,true,false,false,false]

/-- Exact two-tick local preimage. Every exterior continuation yields the
same nearest six outputs, and exactly three eight-cell words produce the marker. -/
theorem predecessor (a b c d e f g h l r : Bool) (rest : List Bool) :
    (step2 (a::b::c::d::e::f::g::h::rest) l r).take 6 = anchor ↔
    a=false ∧ b=false ∧ c=false ∧ d=true ∧ e=false ∧ f=false ∧ (g || h)=true := by
  change (step2 [a,b,c,d,e,f,g,h] false false).take 6 = anchor ↔ _
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

private def different (w : List Bool) := w.take 6 != anchor

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem exits : trap.all (allSucc different) = true := by decide +kernel

/-- After any entry into the official 16-site trap, the six-cell marker
111000 is absent at every strictly later odd-time observation. -/
theorem after_entry (R : Nat → Bool) (t : Nat) (odd : t%2=1)
    (entry : win R t ∈ trap) (n : Nat) :
    (win R (t+2*(n+1))).take 6 ≠ anchor := by
  have prior := win_mem_trap R odd entry n
  have h := win_next R exits (t:=t+2*n) (by omega) prior
  rw [show t+2*(n+1)=t+2*n+2 by omega]
  simpa only [different,bne_iff_ne] using h

/-- The six actual sites at the anchor tick are exactly the disappearing marker. -/
theorem marker_at_293 : (win empty 293).take 6 = anchor := by
  rw [win_empty_293]
  decide +kernel

/-- At all positive double-step offsets from 293, even recreating the nearest
six cells of the original forcing window is impossible for the genuine empty east. -/
theorem cannot_restart (n : Nat) (positive : 0 < n) :
    (win empty (293+2*n)).take 6 ≠ (win empty 293).take 6 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [marker_at_293]
  exact after_entry empty 293 (by decide) entry_empty j

end Rule30Submission.NoReturn
