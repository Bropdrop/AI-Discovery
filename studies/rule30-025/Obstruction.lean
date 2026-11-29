import Pivot
import Diamond
namespace Rule30Submission.Obstruction
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.Diamond Rule30Submission.PeriodEcho

-- All genuine source samples in this parity occur at or after t=18+d.
theorem progression_odd (P : Nat) (hp : 0<P) :
    ∃ K, 0<K ∧ 256∣K ∧ ∀ d, 256≤d → K∣d → ∀ T, T≤18+d →
      (∀ t≥T, cell (t+P) 0=cell t 0) → bonds d (18+d) 0=true := by
  obtain ⟨K,pos,mul,kill⟩ := tail_multiples P hp
  refine ⟨K,pos,mul,?_⟩
  intro d large multiple T late_ per
  have id := telescope d (18+d) 0
  have e := Pivot.asymmetry d large (dvd_trans mul multiple)
  have edge : ends d (18+d) 0=true := by simpa only [ends,zero_sub,zero_add] using e
  rw [kill d multiple (fun t => cell t 0) T per _ late_,edge] at id
  exact (by decide : ∀ b : Bool, false=xor true b → b=true) _ id

end Rule30Submission.Obstruction
