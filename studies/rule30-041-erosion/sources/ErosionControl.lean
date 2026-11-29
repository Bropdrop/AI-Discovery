import Reservoir

/-!
An unbounded finite-seed control for retaining checkerboard growth.
The seed depends on H. This is not a claim about the singleton.
-/

namespace Rule30Submission.CheckerboardErosionControl

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth

def Exact (f : Row) (w : Nat) (r : Int) : Prop :=
  Matches f w r true ∧ ¬ Matches f (w+1) r true

private theorem black_of_match (f : Row) (w : Nat) (r : Int)
    (pos : 0<w) (fit : Matches f w r true) : f r=true := by
  obtain ⟨v,rfl⟩ : ∃ v, w=v+1 := ⟨w-1,by omega⟩
  simp only [Matches, scan, Bool.and_eq_true, decide_eq_true_eq] at fit
  exact fit.1

/-- At a fixed black endpoint the exact width decreases by one every tick,
all the way to zero, independently of the eastern exterior. -/
theorem exact_erosion (x : Row) (t w : Nat) (r : Int)
    (start : Exact (evol x t) w r) :
    ∀ k, k≤w → Exact (evol x (t+k)) (w-k) r := by
  intro k
  induction k with
  | zero => intro _; simpa using start
  | succ k ih =>
    intro bound
    obtain ⟨fit,miss⟩ := ih (by omega)
    have on := black_of_match (evol x (t+k)) (w-k) r (by omega) fit
    have same : next (evol x (t+k)) = evol x (t+(k+1)) := by
      funext p
      rw [show t+(k+1)=(t+k)+1 by omega]
      rfl
    have length : w-(k+1)+1=w-k := by omega
    constructor
    · have h := (hold (evol x (t+k)) r (w-(k+1)) on).mpr
        (by simpa only [length] using fit)
      simpa only [same] using h
    · intro h
      rw [←same] at h
      have old := (hold (evol x (t+k)) r (w-(k+1)+1) on).mp h
      apply miss
      simpa only [length] using old

/-- For each H>0 a finite seed first has the certified H-step growth chain,
then loses all but four cells at the same fixed endpoint -2. There is no
uniform retained-width lower bound from the size of an earlier patch. -/
theorem arbitrary_growth_then_four (H : Nat) (positive : 0<H) :
    ∃ x : Row,
      (∀ p, p < -2-4*(H : Int) ∨ -(H : Int)<p → x p=false) ∧
      x (-(H : Int))=true ∧
      (∀ k, k≤H → Exact (evol x k) (2+3*k)
        (-2-4*(H : Int)+4*(k : Int))) ∧
      Exact (evol x (4*H-2)) 4 (-2) := by
  obtain ⟨x,finite,edge,growth⟩ :=
    Rule30Submission.FiniteGrowth.arbitrary_finite_seed H positive
  have peak : Exact (evol x H) (2+3*H) (-2) := by
    simpa only [Exact, show 2+3*H+1=3+3*H by omega,
      show (-2 : Int)-4*(H : Int)+4*(H : Int) = -2 by omega]
      using growth H (Nat.le_refl _)
  have late := exact_erosion x H (2+3*H) (-2) peak (3*H-2) (by omega)
  refine ⟨x,finite,edge,?_,?_⟩
  · intro k hk
    simpa only [Exact, show 2+3*k+1=3+3*k by omega] using growth k hk
  · simpa only [show H+(3*H-2)=4*H-2 by omega,
      show 2+3*H-(3*H-2)=4 by omega] using late

end Rule30Submission.CheckerboardErosionControl
