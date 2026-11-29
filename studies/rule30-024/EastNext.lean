import R023

namespace Rule30Submission.EastNext
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory

def fires (h t : Nat) := Q t ((t:Int)-h)

private theorem source_word (h t : Nat) :
    fires (h+1) t = (R (h+1) t && R h t) := by
  unfold fires Q R
  rw [show (t:Int)-(h+1:Nat)+1=t-h by omega]

theorem firing_clocks (t : Nat) :
    fires 3 (t+8)=fires 3 t ∧ fires 4 (t+8)=fires 4 t := by
  have p₃ : Per 3 8 := R_periodic 3
  have p₂ : Per 2 8 := per_mono_all (j:=2) p₃ 2 (by decide)
  have p₄ : Per 4 8 := (per_succ_iff p₃).mpr (by decide +kernel)
  constructor
  · rw [source_word 2,source_word 2,p₃,p₂]
  · rw [source_word 3,source_word 3,p₄,p₃]

-- The driven block is translated by -B, so its deciding site B becomes zero.
def block (h B : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => fun x => xor (L (block h B n) x)
      (decide (x=(1:Int)+n-h) && fires h (B+1+n))

private theorem align (h m t : Nat) (clock : ∀ t, fires h (t+8)=fires h t) :
    fires h (8*m+t)=fires h t := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 8*(m+1)+t=(8*m+t)+8 by omega,clock,ih]

private theorem shifted (h m n : Nat) (clock : ∀ t, fires h (t+8)=fires h t) :
    block h (8*m) n=block h 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [block,ih,Nat.zero_add,Nat.add_assoc,align h m _ clock]

theorem distinct_block_bits (m : Nat) :
    block 3 (8*m) 8 0=true ∧ block 4 (8*m) 8 0=false := by
  rw [shifted 3 m 8 (fun t => (firing_clocks t).1),
      shifted 4 m 8 (fun t => (firing_clocks t).2)]
  decide +kernel

end Rule30Submission.EastNext
