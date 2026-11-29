import SampleSchedule
import ActualEntry

namespace Rule30Submission.LateSplice
open Ruliology.CellularAutomata Rule30Ether Rule30GateTrap Rule30PeriodTwoCoupled
  Rule30PeriodTwoSideways Rule30StripCertificates
open Rule30Submission.SampleSchedule

/-- An arbitrary finite initial segment cannot make a Thue--Morse-coded tail
satisfy the unbounded-excess repetition criterion. -/
theorem tail_bound (v : Nat → Bool) (N : Nat) (tail : ∀ t, v (N+t) = gate t)
    (s ℓ p : Nat) (hp : 0<p)
    (per : ∀ t, s≤t → t+p≤s+ℓ → v (t+p)=v t) : ℓ < 2*p+90+N := by
  by_cases short : ℓ < N
  · omega
  · have h := limited s (ℓ-N) p hp (fun t hs hf => by
        rw [←tail,←tail]
        exact (show N+(t+p)=N+t+p by omega) ▸ per (N+t) (by omega) (by omega))
    omega

def genuine19 (n : Nat) := rowOf (drv altCol empty) (293+2*n) 0 19

theorem genuine_start : genuine19 0 = seg (fun i => (311559:Nat).testBit i) 19 :=
  Rule30Submission.ActualEntry.actual_row_19

/-- The family of true 19-cell windows is a single path of the strip graph. -/
theorem genuine_steps (n : Nat) :
    ∃ a b, genuine19 (n+1) = step2 (genuine19 n) a b := by
  let t := 293+2*n
  have h₁ := rowOf_succ (drv_isR30 altCol empty) t 0 19
  have h₂ := rowOf_succ (drv_isR30 altCol empty) (t+1) 0 19
  rw [drv_col0] at h₁ h₂
  have w : altCol t = false := by unfold altCol; simp [t]
  have b : altCol (t+1) = true := by unfold altCol; simp [t]; omega
  rw [w] at h₁
  rw [b] at h₂
  refine ⟨drv altCol empty t 20, drv altCol empty (t+1) 20, ?_⟩
  change rowOf (drv altCol empty) (293+2*(n+1)) 0 19 = _
  rw [show 293+2*(n+1)=t+1+1 by dsimp [t]; omega,h₂,h₁]
  rfl

end Rule30Submission.LateSplice
