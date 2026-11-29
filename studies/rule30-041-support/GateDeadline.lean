import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# A quantitative escape deadline for a periodic eastern gate

The official kit already proves that an eventually periodic eastern gate has an
infinitely supported sideways reconstruction. The preserved eastern-support
continuation also gives finite-window localization and a bounded-gap estimate
(`Rule30Submission.EasternSupport.black_in_every_interval`). This file records
an independently developed finite-center escape corollary and its direct proof
from `jen_clock`; it is not a new gate-family exclusion. It does not prove that
an arbitrary singleton eastern gate is eventually periodic, and it does not
settle Q01, CQ01, or a prize target.
-/

namespace Rule30Submission.GateDeadline

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30ZeroBoundary
open Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

/-- If the alternating-driven eastern gate is `p`-periodic from sample `K`,
every western row supported through depth `W` loses center alternation by
physical tick `W + 4*K + 4*p`. No support assumption is made on the east. -/
theorem periodic_gate_escape (L R : Nat → Bool) (W K p : Nat)
    (support : ∀ k, W < k → L k = false) (hp : 0 < p)
    (gate : ∀ s, K ≤ s → u R (s+p) = u R s) :
    ∃ d, 1 ≤ d ∧ d ≤ W+4*K+4*p ∧
      evol (glue L R) d 0 ≠ altCol d := by
  refine Classical.byContradiction fun absent => ?_
  have quiet (d : Nat) (hd : 1 ≤ d) (upper : d ≤ W+4*K+4*p) :
      evol (glue L R) d 0 = altCol d :=
    Classical.byContradiction fun bad => absent ⟨d,hd,upper,bad⟩
  have agree : ∀ d, d ≤ W+4*K+4*p →
      evol (glue L R) d 0 = altCol d := by
    intro d hd
    by_cases zero : d = 0
    · subst d
      simp [evol,glue,altCol]
    · exact quiet d (by omega) hd
  have meets := (alternates_iff_meets L R (W+4*K+4*p)).1 agree
  have first : L 1 = true := by
    have h := meets 0 (by omega)
    exact h
  obtain ⟨m,hm,black,white⟩ := last_black first W support
  have width : m ≤ W := by
    apply Nat.le_of_not_lt
    intro h
    have hwhite := support m h
    rw [black] at hwhite
    contradiction
  have trace (t : Nat) (ht : t < W+4*K+4*p) :
      zrow L t 1 = alt (fun s => !u R s) t := meets t ht
  have bound := jen_clock hm black white
    (T := 2*K) (ℓ := 2*K+W+4*p-1) (P := 2*p) (by omega)
    (fun t ht hend => by
      rw [trace (t+2*p) (by omega), trace t (by omega)]
      obtain ⟨s,rfl | rfl⟩ : ∃ s, t=2*s ∨ t=2*s+1 :=
        ⟨t/2,by omega⟩
      · rw [show 2*s+2*p=2*(s+p) by omega,alt_even,alt_even]
      · rw [show 2*s+1+2*p=2*(s+p)+1 by omega,alt_odd,alt_odd,
          gate s (by omega)])
  omega

/-- A periodic eastern gate forces a black reconstructed western cell after
every depth cutoff, with the explicit upper bound `W + 4*K + 4*p`.
This is a quantitative form of the kit's already proved nonfinite-support
implication, not a periodicity theorem for the physical singleton gate. -/
theorem reconstructed_black_before (R : Nat → Bool) (W K p : Nat)
    (hp : 0 < p) (gate : ∀ s, K ≤ s → u R (s+p) = u R s) :
    ∃ d, W < d ∧ d ≤ W+4*K+4*p ∧ Psi R d = true := by
  refine Classical.byContradiction fun absent => ?_
  have zeros (i : Nat) (lo : W < i) (hi : i ≤ W+4*K+4*p) :
      Psi R i = false := by
    cases h : Psi R i with
    | false => rfl
    | true => exact False.elim (absent ⟨i,lo,hi,h⟩)
  let L := truncate (Psi R) W
  have agree (i : Nat) (hi : i ≤ W+4*K+4*p) : L i = Psi R i := by
    dsimp only [L]
    unfold truncate
    by_cases small : i ≤ W
    · simp [small]
    · rw [zeros i (by omega) hi]
      rfl
  obtain ⟨d,hd,upper,bad⟩ := periodic_gate_escape L R W K p
    (truncate_fin (Psi R) W) hp gate
  apply bad
  apply ((alternates_iff_meets L R d).2 ?_) d (Nat.le_refl d)
  intro t ht
  unfold Meets
  rw [zrow_light_cone t 1 (fun i _ hi => agree i (by omega))]
  exact Psi_col R t

end Rule30Submission.GateDeadline
