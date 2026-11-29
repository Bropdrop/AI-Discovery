import EtherSupport

namespace Rule30Submission.SingletonDeadline
open Ruliology.CellularAutomata Rule30EtherFamilies Rule30PeriodTwoCoupled
  Rule30PeriodTwoSideways Rule30ZeroBoundary Rule30Realization Rule30Jen
open Rule30Submission.EasternEther

def east (T : Nat) (p : Nat) : Bool := cell T (p:Int)
private def west (T : Nat) (p : Nat) : Bool := cell T (-(p:Int))

private theorem snapshot (T : Nat) (h : cell T 0 = true) :
    glue (west T) (east T) = cell T := by
  funext p
  by_cases neg : p < 0
  · simp only [glue,ite_eq_left neg,west]
    congr 1; omega
  · by_cases zero : p = 0
    · subst p; simp [glue,h]
    · simp only [glue,ite_eq_right neg,ite_eq_right zero,east]
      congr 1; omega

private theorem restart (T d : Nat) (p : Int) : evol (cell T) d p = cell (T+d) p := by
  have h := Rule30ZeroBoundaryBarriers.evol_restart seed T d p
  simpa only [evol_seed] using h

/-- One black in the reconstructed west strictly past the singleton support at
the fixed launch row already certifies an actual center failure by that depth. -/
theorem beyond_edge (T D : Nat) (black : cell T 0 = true) (far : T < D)
    (lit : Psi (east T) D = true) : ∃ d, 0 < d ∧ d ≤ D ∧
    (∀ t < d, cell (T+t) 0 = altCol t) ∧ cell (T+d) 0 ≠ altCol d := by
  have zero : west T D = false := cell_eq_false_of_lt _ _ (by omega)
  let bad : Nat → Prop := fun i => 0 < i ∧ west T i ≠ Psi (east T) i
  have last : bad D := ⟨by omega,by rw [zero,lit]; decide⟩
  have ex : ∃ i,bad i := ⟨D,last⟩
  classical
  let d := Nat.find ex
  obtain ⟨pos,neq⟩ : bad d := Nat.find_spec ex
  have before (i : Nat) (hi : 1 ≤ i) (prior : i < d) : west T i = Psi (east T) i := by
    by_contra ne
    exact Nat.find_min ex prior ⟨hi,ne⟩
  have out := exact_death_center pos before neq
  rw [snapshot T black] at out
  exact ⟨d,pos,Nat.find_min' ex last,by simpa only [restart] using out⟩

/-- A finite gate word suffices to compute one bit. It is enough to agree
with the phase-3 ether at all sampled times that can reach this depth. -/
theorem finite_ether_bit (R : Nat → Bool) (k : Nat) (hk : 0 < k)
    (agree : ∀ s, 2*s+2 ≤ k → u R s = (s%2 == 1)) :
    Psi R k = decide (k%7 ≠ 2) := by
  have eq : Psi R k = Psi R31 k := by
    apply Theta_dep
    intro s hs
    rw [agree s hs, u_R31]
  exact eq.trans (support_of_kicks R31 u_R31 k hk)

/-- Start from a black singleton center at actual age T. Drive the actual
eastern half from that fixed row with the proposed alternating boundary. If
just the first floor(nextBlack(T)/2) white-phase gates match the stated word,
the real singleton center first departs by nextBlack(T), at most T+2 ticks.
No continuation of the gate match or of the alternating center is assumed. -/
theorem break_from_gate_prefix (T : Nat) (black : cell T 0 = true)
    (agree : ∀ s, 2*s+2 ≤ nextBlack T → u (east T) s = (s%2 == 1)) :
    ∃ d, 0 < d ∧ d ≤ nextBlack T ∧ d ≤ T+2 ∧
    (∀ t < d, cell (T+t) 0 = altCol t) ∧ cell (T+d) 0 ≠ altCol d := by
  have spec : T < nextBlack T ∧ nextBlack T ≤ T+2 ∧ (nextBlack T)%7 ≠ 2 := by
    unfold nextBlack
    split <;> refine ⟨by omega,by omega,by omega⟩
  have lit := finite_ether_bit (east T) (nextBlack T) (by omega) agree
  have bit : Psi (east T) (nextBlack T) = true := by simpa [spec.2.2] using lit
  obtain ⟨d,pos,bound,prefixEq,fails⟩ := beyond_edge T _ black spec.1 bit
  exact ⟨d,pos,bound,by omega,prefixEq,fails⟩

end Rule30Submission.SingletonDeadline
