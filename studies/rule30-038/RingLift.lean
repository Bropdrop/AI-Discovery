import RingWindow
import RingGlue
import Return
import Mathlib.Algebra.Ring.Periodic

namespace Rule30Submission.RingLift
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30InverseSpatialPeriod
open VacuumTree Function

/-- A physically white final collar suffices for a complete vacuum ancestor
at the same center and with the same phase throughout the input word. -/
theorem lift (u : Nat→Nat→Bool) (k : Nat)
    (law : ∀t<k,∀j,u (t+1) (j+1)=rule (u t j) (u t (j+1)) (u t (j+2)))
    (zero : ∀j,j≤RingWindow.width k+1 → u k j=false) :
    ∃v:Int→Bool,(F^[k]) v=white ∧ ∀t≤k,evol v t 0=u t 0 := by
  obtain ⟨p,hp,cap,joins⟩:=RingWindow.seam u k law zero
  obtain ⟨v,per,ag⟩:=RingGlue.glue u k p hp law joins
  refine ⟨v,?_,fun t ht=>by simpa using ag t ht 0 (by omega)⟩
  rw [iterF]
  funext z
  have periodic : Function.Periodic (evol v k) (p:Int):=propagate_period (p:=p) per k
  have eq1 := periodic.sub_int_mul_eq (x:=z) (z/(p:Int))
  simp only [Int.cast_id] at eq1
  rw [show z-z/(p:Int)*(p:Int)=z%(p:Int) by rw [Int.mul_comm]; exact (Int.emod_def _ _).symm] at eq1
  have modp := Int.emod_lt_of_pos z (show 0<(p:Int) by omega)
  have mod0 :=Int.emod_nonneg z (show (p:Int)≠0 by omega)
  let q:=(z%(p:Int)).toNat
  have castq : (q:Int)=z%(p:Int):=Int.toNat_of_nonneg mod0
  have qq : q≤p := by omega
  exact eq1.symm.trans ((castq ▸ ag k (le_refl _) q qq).trans (zero q (by omega)))

end Rule30Submission.RingLift
