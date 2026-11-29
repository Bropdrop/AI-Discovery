import TrappedMorse
import BoundaryRule

namespace Rule30Submission.OuterGuard
open Ruliology.CellularAutomata Rule30Realization
open Rule30Submission.TrappedMorse Rule30Submission.BoundaryRule

private theorem same_approach (f g : Nat → Bool) (i : Nat) (bound : i ≤ 26) :
    field f i = field g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change update (field f i) (command f i) = update (field g i) (command g i)
    rw [ih (by omega)]
    simp [command,show i<26 by omega]

/-- The first route to the 18-cell coding states has an edge prohibited by
the universal two-tick copy law. The two displayed white-phase rows alone
are already incompatible with any genuine whole-line extension. -/
theorem approach_has_no_extension (f : Nat → Bool) (x : Int → Bool) (t : Nat) :
    ¬ ((∀ j : Fin 18, evol x t ((j.val:Int)+1) = (field f 13).getD j.val false) ∧
       (∀ j : Fin 18, evol x (t+2) ((j.val:Int)+1) = (field f 14).getD j.val false)) := by
  rintro ⟨old,later⟩
  have a := old 15
  have b := old 16
  have c := old 17
  have d := later 17
  rw [same_approach f (fun _ => false) 13 (by decide)] at a b c
  rw [same_approach f (fun _ => false) 14 (by decide)] at d
  have values : (field (fun _ => false) 13).getD 15 false = false ∧
      (field (fun _ => false) 13).getD 16 false = true ∧
      (field (fun _ => false) 13).getD 17 false = false ∧
      (field (fun _ => false) 14).getD 17 false = true := by decide +kernel
  have copyBit := copy_in_orbit x t 18 (b.trans values.2.1) (c.trans values.2.2.1)
  have bad : true = false := (d.trans values.2.2.2).symm.trans (copyBit.trans (a.trans values.1))
  contradiction

end Rule30Submission.OuterGuard
