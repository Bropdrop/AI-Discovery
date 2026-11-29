import MixedObserver

namespace Rule30Submission.SevenEscape
open Ruliology.CellularAutomata Rule30Jen

/-- The specified period word, written from absolute phase zero. -/
def driver (phase : Nat) := !(phase%12==4 || phase%12==8)

abbrev Node := Nat × Nat

/-- Decide the seven ordinary Rule 30 cells using the free eastern bit.
    Bit zero of the row is the first cell to the right of the driver. -/
def Step (s u : Node) : Prop :=
  u.1=(s.1+1)%12 ∧ u.2<128 ∧ ∃ east : Bool, ∀ j : Fin 7,
    u.2.testBit j.val = rule (if j.val=0 then driver s.1 else s.2.testBit (j.val-1))
      (s.2.testBit j.val) (if j.val=6 then east else s.2.testBit (j.val+1))

def mask (s : Node) := driver s.1 || s.2.testBit 0

-- The preterminal rows of the length-36 and length-48 return walks.
private def short : Array Nat := #[
  0,65,98,54,18,63,0,1,2,7,8,29,36,63,0,65,98,55,16,57,14,19,60,7,
  8,29,36,63,0,64,97,50,94,67,100,63]
private def long : Array Nat := #[
  0,65,98,54,18,63,0,1,2,7,72,125,4,15,16,57,14,19,60,7,8,28,39,56,
  13,20,55,16,57,15,16,57,14,19,60,7,8,29,36,63,0,64,97,50,94,67,100,63]

def loop (b : Bool) (n : Nat) : Node :=
  (n%12,((if b then long++short else short++long)[n]?).getD 0)
private def SafeStep (s u : Node) : Prop := Step s u ∧ s≠(0,58)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem certificate : ∀ b (i : Fin 84),
    SafeStep (loop b i.val) (loop b (i.val+1)) := by
  unfold SafeStep Step
  decide

/-- The seven-cell relaxation starting from white has an infinite path whose
    mask is not eventually periodic and which never encounters row 58 at
    phase zero. Its two generating loops differ at phase four, tick 28. -/
theorem escape :
    ∃ z : Nat → Node, z 0=(0,0) ∧ (∀ n,Step (z n) (z (n+1))) ∧
      (∀ n,(z n).1=n%12 ∧ z n≠(0,58)) ∧ ¬ EventuallyPeriodic (fun n=>mask (z n)) := by
  obtain ⟨z,init,edges,aper⟩:=MixedObserver.mixed_paths SafeStep mask (0,0) loop 84 28
    (by decide) (by decide) (by decide)
    (fun b i hi=>certificate b ⟨i,hi⟩) (by decide)
  have phase (n : Nat) : (z n).1=n%12 := by
    induction n with
    | zero => rw [init]
    | succ n ih =>
      rw [(edges n).1.1,ih]
      omega
  exact ⟨z,init,fun n=>(edges n).1,fun n=>⟨phase n,(edges n).2⟩,aper⟩

end Rule30Submission.SevenEscape
