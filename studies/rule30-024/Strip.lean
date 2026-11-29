import R019

namespace Rule30Submission.Strip
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Filter

-- The singleton row is already white to the west of its expanding edge.
def west (H t : Nat) : Field := fun x =>
  if x ≤ (H:Int)+1-t then cell t x else false

def sources (H t : Nat) : Field := fun x =>
  if x ≤ (H:Int)-t then Q t x else false

def boundary (H t : Nat) : Field := fun x =>
  if x = (H:Int)+1-t then xor (D H t) (D (H+1) t)
  else if x = (H:Int)+2-t then D (H+1) t else false

private theorem actual (t : Nat) (x : Int) :
    cell (t+1) x=xor (L (cell t) x) (Q t x) := by
  exact (by decide : ∀ a b c : Bool,rule a b c=xor (three a b c) (b && c)) _ _ _

theorem strip_step (H t : Nat) :
    west H (t+1)=add (add (L (west H t)) (sources H t)) (boundary H t) := by
  funext x
  by_cases h : x≤(H:Int)-t
  · simp only [west,sources,boundary,L,add,
      ite_eq_left (by omega : x≤(H:Int)+1-(t+1:Nat)),
      ite_eq_left (by omega : x-1≤(H:Int)+1-t),
      ite_eq_left (by omega : x≤(H:Int)+1-t),
      ite_eq_left (by omega : x+1≤(H:Int)+1-t),ite_eq_left h,
      ite_eq_right (by omega : x≠(H:Int)+1-t),ite_eq_right (by omega : x≠(H:Int)+2-t),
      Bool.xor_false]
    exact actual t x
  by_cases a : x=(H:Int)+1-t
  · subst x
    simp only [west,sources,boundary,add,L,D,three,
      ite_eq_right (by omega : ¬ (H:Int)+1-t≤(H:Int)+1-(t+1:Nat)),
      ite_eq_right h,ite_eq_left (by omega : (H:Int)+1-t-1≤(H:Int)+1-t),
      ite_eq_left (by omega : (H:Int)+1-t≤(H:Int)+1-t),
      ite_eq_right (by omega : ¬ (H:Int)+1-t+1≤(H:Int)+1-t),
      Bool.xor_false]
    rw [show (H:Int)+1-t-1=(H:Int)-t by omega]
    simp [Nat.cast_add]
  by_cases b : x=(H:Int)+2-t
  · subst x
    simp only [west,sources,boundary,add,L,D,three,
      ite_eq_right (by omega : ¬ (H:Int)+2-t≤(H:Int)+1-(t+1:Nat)),
      ite_eq_right h,ite_eq_right a,ite_eq_left (by omega : (H:Int)+2-t-1≤(H:Int)+1-t),
      ite_eq_right (by omega : ¬(H:Int)+2-t≤(H:Int)+1-t),
      ite_eq_right (by omega : ¬(H:Int)+2-t+1≤(H:Int)+1-t),Bool.xor_false]
    rw [show (H:Int)+2-t-1=(H:Int)+1-t by omega]
    simp [Nat.cast_add]
  · simp only [west,sources,boundary,add,L,three,
      ite_eq_right (by omega : ¬x≤(H:Int)+1-(t+1:Nat)),ite_eq_right h,
      ite_eq_right a,ite_eq_right b,ite_eq_right (by omega : ¬x-1≤(H:Int)+1-t),
      ite_eq_right (by omega : ¬x≤(H:Int)+1-t),ite_eq_right (by omega : ¬x+1≤(H:Int)+1-t),
      Bool.xor_false]

def drive (input : Nat → Field) (B : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (drive input B n)) (input (B+n))

private theorem lin (x y : Field) : L (add x y)=add (L x) (L y) := by
  funext p; simp [L,three,add,Bool.xor_left_comm,Bool.xor_comm]

theorem strip_history (H B n : Nat) :
    west H (B+n)=add (add (run (west H B) n) (drive (sources H) B n))
      (drive (boundary H) B n) := by
  induction n with
  | zero => funext x; simp [add,run,drive]
  | succ n ih =>
    rw [show B+(n+1)=B+n+1 by omega,strip_step,ih,lin,lin]
    funext x; simp [add,drive,run,Bool.xor_left_comm,Bool.xor_comm]

-- Once the retained row lies strictly west of the center it stays so.
theorem center_transfer (H B n : Nat) (cut : H+1<B) :
    drive (sources H) B n 0 =
      xor (run (west H B) n 0) (drive (boundary H) B n 0) := by
  have eqn := congrFun (strip_history H B n) 0
  simp only [west,ite_eq_right (by omega : ¬(0:Int)≤(H:Int)+1-(B+n:Nat)),add] at eqn
  exact (by decide : ∀ a b c : Bool,false=xor (xor a b) c → b=xor a c) _ _ _ eqn

private theorem start_xor (B : Nat) (f g : Nat → Bool) (n : Nat) :
    startAt B (fun t => xor (f t) (g t)) n=xor (startAt B f n) (startAt B g n) := by
  unfold startAt; split <;> rfl

theorem filtered_transfer (H B q P n : Nat) (cut : H+1<B) :
    extract q P (startAt B (fun t => drive (sources H) B t 0)) n =
      xor (extract q P (startAt B (readout (west H B))) n)
        (extract q P (startAt B (fun t => drive (boundary H) B t 0)) n) := by
  have eqf : (fun t => drive (sources H) B t 0)=
      (fun t => xor (readout (west H B) t) (drive (boundary H) B t 0)) :=
    funext fun _ => center_transfer _ _ _ cut
  rw [eqf]
  simp only [extract,phase,Rule30Submission.Blocks.lag,start_xor]
  exact (by decide : ∀ a b c d e f g h : Bool,
    xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) =
      xor (xor (xor a c) (xor e g)) (xor (xor b d) (xor f h))) _ _ _ _ _ _ _ _

end Rule30Submission.Strip
