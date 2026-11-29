import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

namespace Rule30Submission.SupportControls

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30PeriodTwoCoupled Rule30PeriodTwoSideways
open Rule30Ether Rule30ZeroBoundary Rule30ZeroBoundary.IntegerForm

/-- A finite full-line seed, not the centered singleton. -/
def tripleSeed (p : Int) : Bool := decide (-2 ≤ p ∧ p ≤ 0)

theorem triple_support :
    ∀ p : Int, p < -2 ∨ 0 < p → tripleSeed p = false := by
  intro p hp
  have outside : ¬ (-2 ≤ p ∧ p ≤ 0) := by omega
  simp [tripleSeed, outside]

/-- The W+2 deadline for special locking prefixes cannot be extended to
an empty eastern half: W=2, but alternation survives through tick five. -/
theorem triple_center_readings :
    ([0,1,2,3,4,5,6] : List Nat).map (fun t => evol tripleSeed t 0) =
      [true,false,true,false,true,false,false] := by
  decide +kernel

theorem triple_first_mismatch :
    (∀ t, t < 6 → evol tripleSeed t 0 = altCol t) ∧
      evol tripleSeed 6 0 ≠ altCol 6 := by
  constructor
  · intro t ht
    have cases' : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Actual driven-empty gate samples, with no omitted black samples in the
interval. Two 3-gaps are separated by ten 5-gaps, disproving an odd-gap-run
substitution suggested by an earlier finite prefix. -/
theorem empty_gate_even_gap_run :
    ((List.range 57).filter (fun i => u empty (254+i))).map (fun i => 254+i) =
      [254,257,262,267,272,277,282,287,292,297,302,307,310] := by
  simp only [u_empty_eq_decide_mod_four]
  decide +kernel

private theorem empty_driver_reading (s k : Nat) :
    drv altCol empty (2*s+1) (k+1) = (FR1 (iter GR s 0)).testBit k := by
  have hc : ∀ p, 1 ≤ p → empty p = rowOfNat 0 p := by
    intro p hp
    obtain ⟨j,rfl⟩ : ∃ j,p=j+1 := ⟨p-1,by omega⟩
    simp [empty,rowOfNat]
  rw [drv_congr hc, (drv_altCol_rowOfNat_even_odd 0 s).2 k]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- At a genuine later black gate of the empty driven east, the reported
site-6/site-7 relation holds, but its direct one-cell extension fails.
Sample 151 is physical white tick 303. The west is the exact sideways
reconstruction, not an independently chosen boundary or the singleton. -/
theorem empty_reflection_extension_failure :
    u empty 151 = true ∧
    drv altCol empty 303 6 = false ∧
    zrow (Psi empty) 303 7 = false ∧
    drv altCol empty 303 7 = true ∧
    zrow (Psi empty) 303 8 = false := by
  have east6 : drv altCol empty 303 6 = false :=
    (empty_driver_reading 151 5).trans (by decide +kernel)
  have east7 : drv altCol empty 303 7 = true :=
    (empty_driver_reading 151 6).trans (by decide +kernel)
  have west7 : zrow (Psi empty) 303 7 = false := by
    unfold Psi Theta
    rw [zrow_lam]
    simp only [recon,alt,u_empty_eq_decide_mod_four]
    decide +kernel
  have west8 : zrow (Psi empty) 303 8 = false := by
    unfold Psi Theta
    rw [zrow_lam]
    simp only [recon,alt,u_empty_eq_decide_mod_four]
    decide +kernel
  refine ⟨?_,east6,west7,east7,west8⟩
  rw [u_empty_eq_decide_mod_four]
  decide +kernel

end Rule30Submission.SupportControls
