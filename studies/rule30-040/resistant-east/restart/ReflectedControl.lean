import Ruliology.CellularAutomata.Rule30DrivenPrefix
import Mathlib.Tactic

namespace Rule30Submission.ReflectedControl
open Ruliology.CellularAutomata Rule30Realization Rule30ZeroBoundary Rule30PeriodTwoCoupled
  Rule30PeriodTwoSideways Rule30Ether Rule30DrivenPrefix

def orbit (R : Nat → Bool) := evol (glue (Psi R) R)

private theorem site (R : Nat → Bool) (t : Nat) (j : Int) :
    orbit R t j = gluedRun (Psi R) R t j := evol_glue _ _ (Psi_inX R) (Psi_free R) t j

theorem center (R : Nat → Bool) (t : Nat) : orbit R t 0 = altCol t := by
  rw [site,gluedRun_zero]

private theorem left (R : Nat → Bool) (t k : Nat) (hk : 0 < k) :
    orbit R t (-(k:Int)) = zrow (Psi R) t k := by
  rw [site]; simp only [gluedRun,ite_eq_left (show -(k:Int)<0 by omega),neg_neg,Int.toNat_natCast]

private theorem right (R : Nat → Bool) (t k : Nat) (hk : 0 < k) :
    orbit R t (k:Int) = drv altCol R t k := by
  rw [site]; simp [gluedRun,show ¬ (k:Int)<0 by omega]

private def wall (v : Bool) (i : Nat) := [false,true,true,true,true,true,!v,true].getD i false

theorem west (R : Nat → Bool) (s : Nat) (kick : u R s=true)
    (z₁ : u R (s+1)=false) (z₂ : u R (s+2)=false) :
    orbit R (2*s+1) (-7) = !u R (s+3) ∧ orbit R (2*s+1) (-8) = false := by
  have ev (i : Nat) : zrow (Psi R) (2*s+1+(2*i+1)) 1=true := by
    rw [show 2*s+1+(2*i+1)=2*(s+i+1) by omega]; exact Psi_inX R _
  have od (i : Nat) : zrow (Psi R) (2*s+1+2*i) 1 = !u R (s+i) := by
    rw [show 2*s+1+2*i=2*(s+i)+1 by omega]; exact Psi_free _ _
  have agree (j : Nat) (hj : j<8) : zrow (Psi R) (2*s+1+j) 1=wall (u R (s+3)) j := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    · exact (od 0).trans (by simp [kick,wall])
    · exact ev 0
    · exact (od 1).trans (by rw [z₁];rfl)
    · exact ev 1
    · exact (od 2).trans (by rw [z₂];rfl)
    · exact ev 2
    · exact od 3
    · exact ev 3
  have read (k : Nat) (hk : 0<k) (size : k≤8) :
      orbit R (2*s+1) (-(k:Int)) = recon (wall (u R (s+3))) k 0 := by
    rw [left R _ k hk, history_eq_recon]
    rw [show 2*s+1=0+(2*s+1) by omega, recon_shift]
    apply recon_local
    intro j hj
    simpa only [Nat.zero_add,Nat.add_zero,Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using agree j (by omega)
  refine ⟨(read 7 (by decide) (by decide)).trans ?_, (read 8 (by decide) (by decide)).trans ?_⟩ <;>
    cases u R (s+3) <;> decide +kernel

private theorem eastern_read (s i : Nat) :
    orbit empty (2*s+1) ((i+1:Nat):Int) = (white s).testBit i := by
  exact (right empty _ _ (by omega)).trans (white_sound s i).symm

set_option maxRecDepth 7000 in
/-- Same genuine empty-east next-return type at ticks 303 and 309. The first
reflected pair agrees at both but the next pair fails at 303. -/
theorem empty_control :
    orbit empty 303 1=true ∧ orbit empty 309 1=true ∧ orbit empty 315 1=true ∧
    orbit empty 303 (-7)=false ∧ orbit empty 303 6=false ∧
    orbit empty 303 (-8)=false ∧ orbit empty 303 7=true ∧
    orbit empty 309 (-7)=false ∧ orbit empty 309 6=false ∧
    orbit empty 309 (-8)=false ∧ orbit empty 309 7=false := by
  have val (r : Nat) : u empty r = (white r).testBit 0 := (white_gate r).symm
  have prior := west empty 151 (by rw [val];decide +kernel) (by rw [val];decide +kernel) (by rw [val];decide +kernel)
  have next := west empty 154 (by rw [val];decide +kernel) (by rw [val];decide +kernel) (by rw [val];decide +kernel)
  have third : u empty (151+3)=true := by rw [val]; decide +kernel
  have fourth : u empty (154+3)=true := by rw [val]; decide +kernel
  rw [third] at prior
  rw [fourth] at next
  refine ⟨?_,?_,?_,prior.1,?_,prior.2,?_,next.1,?_,next.2,?_⟩
  · exact (eastern_read 151 0).trans (by decide +kernel)
  · exact (eastern_read 154 0).trans (by decide +kernel)
  · exact (eastern_read 157 0).trans (by decide +kernel)
  · exact (eastern_read 151 5).trans (by decide +kernel)
  · exact (eastern_read 151 6).trans (by decide +kernel)
  · exact (eastern_read 154 5).trans (by decide +kernel)
  · exact (eastern_read 154 6).trans (by decide +kernel)

end Rule30Submission.ReflectedControl
