import CentralFork

namespace Rule30Submission.CentralForkControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CentralFork Rule30Submission.SourceDecoder

private def chart (side : Bool) (t : ZMod 4) := if side then
  (![32,112,25,111] : Fin 4→Nat) ⟨t.val,ZMod.val_lt _⟩ else
  (![4,14,19,125] : Fin 4→Nat) ⟨t.val,ZMod.val_lt _⟩
private def bit (side : Bool) (t : ZMod 4) (x : ZMod 7) := (chart side t).testBit x.val

/-- The two seeds occupy translates of the same spatial period-seven ring. -/
def frame (side : Bool) (x : Int) := bit side 0 (x : ZMod 7)

private theorem laws : ∀ side t x,bit side (t+1) x=rule
    (bit side t (x-1)) (bit side t x) (bit side t (x+1)) := by decide +kernel

private theorem exact_frame (side : Bool) (t : Nat) (x : Int) :
    evol (frame side) t x=bit side (t:ZMod 4) (x:ZMod 7) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [evol,ih,Int.cast_sub,Int.cast_one,Int.cast_add,Nat.cast_add,Nat.cast_one,laws]

private theorem orbit_read : ∀ (side : Bool) (a : ZMod 4),
    bit side a 0=decide (2≤a.val) ∧
    read (bit side a 1) (bit side a 0) (bit side (a+1) 0) (bit side a 2)=decide (2≤a.val) := by
  decide +kernel

/-- Both observed frames read 0011 indefinitely on the same center and on
    the complete two-tick correction, at both sampling parities. They agree
    on the first right bit and differ on the next one. -/
theorem ambiguities :
    (∀ (side : Bool) (t : Nat),
      evol (frame side) t 0=decide (2≤t%4) ∧
      block (evol (frame side)) 0 t=decide (2≤t%4)) ∧
    (evol (frame false) 0 1=false ∧ evol (frame true) 0 1=false ∧
      evol (frame false) 1 1=true ∧ evol (frame true) 1 1=false) := by
  refine ⟨?_,by decide +kernel⟩
  intro side t
  have law : Genuine (evol (frame side)) := fun _ _=>rfl
  rw [extraction _ law]
  simp only [Int.zero_add,exact_frame,Int.cast_zero,Int.cast_one,Int.cast_ofNat,
    Nat.cast_add,Nat.cast_one]
  exact orbit_read side (t:ZMod 4)

end Rule30Submission.CentralForkControl
