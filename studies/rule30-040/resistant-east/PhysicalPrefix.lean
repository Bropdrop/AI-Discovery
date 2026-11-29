import CofinalBridge
import LateSplice

namespace Rule30Submission.PhysicalPrefix
open Rule30Submission.LateSplice Rule30Submission.TrappedMorse
  Rule30Submission.WidthNineteen Rule30Submission.CofinalBridge Rule30Submission.SampleSchedule

private theorem physical_prefix (n : Nat) :
    ∃ p : List (Fin 4), p.length=n ∧ run (row19 311559) p = genuine19 n := by
  induction n with
  | zero => exact ⟨[],rfl,genuine_start.symm⟩
  | succ n ih =>
    obtain ⟨p,len,prev⟩ := ih
    obtain ⟨a,b,next⟩ := genuine_steps n
    have enc : ∀ a b : Bool, ∃ c : Fin 4, c.val.testBit 0 = a ∧ c.val.testBit 1 = b := by decide
    obtain ⟨c,ca,cb⟩ := enc a b
    refine ⟨p++[c],by simp [len],?_⟩
    change (p++[c]).foldl _ _ = _
    rw [List.foldl_append]
    change update (run (row19 311559) p) c.val = _
    rw [prev,next]
    simp only [update,ca,cb]

/-- Follow the actual empty east for any number of double steps after tick
293. The resulting exact 19-site window can be steered to the entire fixed
repetition-avoiding tail after a bridge of at most 41 double steps. -/
theorem after_every_genuine_prefix (n : Nat) :
    ∃ w : List (Fin 4), w.length ≤ 41 ∧ ∀ t,
      (walk (run (genuine19 n) w) (fun q => commands witness Rule30Submission.GapMorse.tm (26+q)) t).headD false =
        gate t := by
  obtain ⟨p,_,h⟩ := physical_prefix n
  obtain ⟨w,len,next⟩ := after_every_prefix p
  refine ⟨w,len,?_⟩
  have eq : run (row19 311559) (p++w) = run (genuine19 n) w := by
    change (p++w).foldl _ _ = _
    rw [List.foldl_append]
    change run (run (row19 311559) p) w = _
    rw [h]
  simpa only [eq] using next

end Rule30Submission.PhysicalPrefix
