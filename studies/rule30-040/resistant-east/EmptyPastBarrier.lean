import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
import Mathlib.Tactic

namespace Rule30Submission.EmptyPastBarrier
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30ZeroBoundary
  Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

/-- If all eastern sites are white one tick later, the old eastern half-line,
including its center, must be monochromatic. -/
theorem blank_preimage (x : Int → Bool) (blank : ∀ p : Int, 1 ≤ p → evol x 1 p = false)
    (k : Nat) : x (k:Int) = x 0 := by
  have parent (p : Int) (hp : 0 ≤ p) : x p = (x (p+1) || x (p+2)) := by
    have h := blank (p+1) (by omega)
    change rule (x (p+1-1)) (x (p+1)) (x (p+1+1)) = false at h
    rw [show p+1-1=p by omega,show p+1+1=p+2 by omega] at h
    exact (by decide : ∀ a b c : Bool, rule a b c = false → a=(b || c)) _ _ _ h
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := parent (k:Int) (by omega)
    have h' := parent ((k:Int)+1) (by omega)
    rw [show (k:Int)+1+1=(k:Int)+2 by omega] at h'
    exact ((by decide : ∀ a b c d : Bool, a=(b || c) → b=(c || d) → b=a)
      _ _ _ _ h h').trans ih

/-- Prescribing a black then a white center in the two ticks before a white
eastern half-line forces every eastern site to have been black on the older row. -/
theorem black_past (y : Int → Bool) (black : y 0 = true) (white : evol y 1 0 = false)
    (blank : ∀ p : Int, 1 ≤ p → evol y 2 p = false) (k : Nat) : y (k:Int) = true := by
  have mid (p : Int) (hp : 1 ≤ p) : evol y 1 p = false := by
    have h := blank_preimage (evol y 1) blank p.toNat
    rw [Int.toNat_of_nonneg (by omega)] at h
    exact h.trans white
  exact (blank_preimage y mid k).trans black

/-- Arbitrarily long alternating futures with the genuine forced empty-east
dynamics are compatible with a finite row, even though no finite two-tick black–
white past can reach that row. No full alternating future for a finite row is claimed. -/
theorem finite_future_no_black_past (H : Nat) : ∃ x : Int → Bool,
    FinConfig x ∧ x 0 = true ∧ (∀ p : Int, 1 ≤ p → x p = false) ∧
    (∀ t ≤ H, evol x t 0 = altCol t) ∧
    ∀ y : Int → Bool, FinConfig y → y 0 = true → evol y 1 0 = false → evol y 2 ≠ x := by
  let L := truncate (Psi empty) H
  let x := glue L empty
  have finite : FinConfig x := glue_fin ⟨H,truncate_fin _ _⟩ ⟨0,fun _ _ => rfl⟩
  have zero : x 0 = true := by simp [x,glue]
  have east (p : Int) (hp : 1 ≤ p) : x p = false := by
    simp [x,glue,show ¬p<0 by omega,show p≠0 by omega,empty]
  refine ⟨x,finite,zero,east,?_,?_⟩
  · apply (alternates_iff_meets L empty H).2
    intro t ht
    unfold Meets
    have same : zrow L t 1 = zrow (Psi empty) t 1 := zrow_light_cone t 1 (fun i _ bound => by
      simp [L,truncate,show i ≤ H by omega])
    rw [same]
    exact Theta_col _ t
  · rintro y ⟨W,hy⟩ hb hw eq
    have lit := black_past y hb hw (fun p hp => by rw [eq]; exact east p hp) (W+1)
    have dark := hy ((W+1:Nat):Int) (by change W < W+1; omega)
    rw [dark] at lit
    contradiction

end Rule30Submission.EmptyPastBarrier
