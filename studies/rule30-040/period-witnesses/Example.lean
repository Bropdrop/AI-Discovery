import WesternWitness
import Blocks
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.Example
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Window
open Rule30Submission.PhaseCover Rule30Submission.WesternWitness Rule30Submission.Blocks

private theorem bits :
    center 1688=true ∧ center 1701=true ∧ center 1689=true ∧ center 1702=false := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [center_eq_bit _ (by decide)]; decide +kernel

theorem block_at_1688 : Layout 1688 13 := by
  intro r hr _
  refine ⟨0,1,by decide,by omega,by omega,?_⟩
  intro k hk
  rw [show 0+k=k by omega]
  have early : k<9 := hk
  have h : ∀ n : Fin 9, centerBits.testBit (1688+n.val)=true := by decide +kernel
  simp only [forecast,Nat.mod_eq_of_lt (show k<13 by omega)]
  rw [center_eq_bit _ (by change _<16384;omega)]
  exact h ⟨k,early⟩

theorem prescribed_example :
    center (1688+13)=center 1688 ∧ center 1689=true ∧ center (1689+13)=false ∧
    (∀ i : Int, (-14 : Int) < i → proposed 1688 13 i=cell 1688 i) ∧ proposed 1688 13 (-14)≠cell 1688 (-14) := by
  obtain ⟨a,b,c,d⟩ := bits
  have prior (t : Nat) (lo : 1688≤t) (hi : t<1689) : center (t+13)=center t := by
    rw [show t=1688 by omega]; exact b.trans a.symm
  have hit : center (1689+13)≠center 1689 := by rw [show 1689+13=1702 by decide,d,c]; decide
  have e := exact_depth 1688 13 1689 (by decide) (by decide) prior hit
  exact ⟨b.trans a.symm,c,d,e⟩

end Rule30Submission.Example
