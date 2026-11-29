import Mathlib.Tactic
import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
import Ruliology.CellularAutomata.Rule30MaskedJen

namespace Rule30Submission.WesternEdge
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Diagonals Rule30LeftReset
  Rule30LeftUnbounded Rule30SettledBarrierEffective Rule30FrontLaw

/-- Each settled-white level supplies a polarized mismatch between age a and age a+2
at the same physical site, simultaneously for EVERY age beyond the explicit threshold. -/
theorem lag_two_marker (n : Nat) :
    ∃ w, n+1 ≤ w ∧ w ≤ 2^(2*2^n) ∧ whiteCount w = n+1 ∧
      ∀ a, 1+(w+2)*2^(n+2) ≤ a →
      cell a ((w:Int)-a) = false ∧ cell (a+2) ((w:Int)-a) = true := by
  obtain ⟨w,hw,hcap,hwhite,hcount,hbefore,_⟩ := exists_exact_whiteCount_settled n
  refine ⟨w,hw,hcap,hcount,?_⟩
  have bound : ∀ j, j ≤ w+2 → frontBound j ≤ 1+(w+2)*2^(n+2) := by
    intro j hj
    apply Nat.le_trans (frontBound_le_count (c:=n+2) ?_)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1)
    intro i hi
    have hmono := wc_mono (show i ≤ w+1 by omega)
    have hsucc := whiteCount_succ_le w
    omega
  obtain ⟨T,black⟩ := D_black_after_white hwhite
  intro a ha
  have hl := white_from_frontBound hwhite a ((bound w (by omega)).trans ha)
  have hr := black_from_frontBound black (a+2) (by have := bound (w+2) le_rfl; omega)
  change cell (a+2) (((w+2:Nat):Int)-((a+2:Nat):Int)) = true at hr
  rw [show (((w+2:Nat):Int)-((a+2:Nat):Int)) = (w:Int)-a by omega] at hr
  exact ⟨hl,hr⟩

/-- A center agreement at lag two must reveal its masked-neighbor difference before
the old edge, with arbitrarily large savings valid at all sufficiently late starts. -/
theorem lag_two_mask (n : Nat) :
    ∃ w, n < w ∧ ∀ a, 1+(w+2)*2^(n+2) ≤ a →
      (∀ s, s ≤ a-w → cell (a+s) 0 = cell (a+2+s) 0) →
      ∃ s, s < a-w ∧ Rule30MaskedJen.orCol 0 (a+s) ≠ Rule30MaskedJen.orCol 0 (a+2+s) := by
  obtain ⟨w,hw,_,_,mark⟩ := lag_two_marker n
  refine ⟨w,by omega,?_⟩
  intro a ha cc
  obtain ⟨white,black⟩ := mark a ha
  have wp : w ≤ a := by
    have := Nat.le_mul_of_pos_right (w+2) (Nat.two_pow_pos (n+2)); omega
  by_contra! same
  have west := (Rule30MaskedJen.determine (a-w) cc same (a-w) 0 (by omega)).1
  simp only [Nat.add_zero] at west
  rw [show (0:Int)-((a-w:Nat):Int) = (w:Int)-a by omega,white,black] at west
  contradiction

end Rule30Submission.WesternEdge
