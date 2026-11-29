import NestWhole
import ControlCore
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.NestControls
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.SourceMemory

/-- At the odd-parity width the selected genuine packet reads one, and the
    independent remaining core also reads one. They cancel in the whole core. -/
theorem controls :
    (NestWhole.shell 0 (Q 1041)=false ∧
     Scale.response (NestWhole.without 1041 (Interior.core 530)) 512 530 0=false) ∧
    (NestWhole.shell 256 (Q 2321)=true ∧
     Scale.response (NestWhole.without 2321 (Interior.core 1298)) 1280 1298 0=true) := by
  have a := NestWhole.split_core 9 512 530 (by decide) (by decide)
  have b := NestWhole.split_core 10 1280 1298 (by decide) (by decide)
  change _ = xor (NestWhole.shell 0 (Q 1041)) _ at a
  change _ = xor (NestWhole.shell 256 (Q 2321)) _ at b
  have f := NestWhole.shell_controls.1
  have g := NestWhole.shell_controls.2.2.2
  rw [ControlCore.independent_controls.1.1,f,Bool.false_xor] at a
  rw [ControlCore.independent_controls.2.1,g,Bool.true_xor] at b
  exact ⟨⟨f,a.symm⟩,g, (by decide : ∀ x : Bool, false = !x → x=true) _ b⟩

end Rule30Submission.NestControls
