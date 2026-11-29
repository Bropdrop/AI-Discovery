import Joined
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.ControlSeam
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.MovingPoly Rule30Submission.Flux

private def word (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => word f n ||| (if f n then 2^n else 0)

private theorem word_bit (f : Nat → Bool) (n j : Nat) :
    (word f n).testBit j=(decide (j<n) && f j) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,Nat.testBit_or,ih]
    rcases lt_trichotomy j n with lt|eq|gt
    · cases e : f n <;> simp [lt,show j<n+1 by omega,show n≠j by omega]
    · subst j; cases e : f n <;> simp
    · cases e : f n <;> simp [show ¬j<n+1 by omega,show ¬j<n by omega,show n≠j by omega]

private def act (w : Nat) : Nat → Nat × Nat
  | 0 => (w,w)
  | n+1 => let (a,b) := act w n; (b,b ^^^ ((a >>> 1) ^^^ a))

private theorem act_bit (w n j : Nat) :
    (act w n).1.testBit j=action n (fun i => w.testBit i) j := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    change ((act w (n+1)).1 ^^^ (((act w n).1 >>> 1) ^^^ (act w n).1)).testBit j=_
    simp [Nat.testBit_xor,Nat.testBit_shiftRight,jh,ih,action,MovingPoly.read,Nat.add_comm]

private theorem local_eq (n j t : Nat) (f g : Nat → Bool)
    (h : ∀ i, i≤n → f (j+i)=g (t+i)) : action n f j=action n g t := by
  induction n using Nat.twoStepInduction generalizing j t with
  | zero => simpa [action,MovingPoly.read] using h 0 (by omega)
  | one => simpa [action,MovingPoly.read] using h 0 (by omega)
  | more n ih jh =>
    change xor (action (n+1) f j) (xor (action n f (j+1)) (action n f j))=_
    rw [jh j t (fun i le => h i (by omega)),ih (j+1) (t+1) (by
      intro i le; simpa only [Nat.add_assoc] using h (1+i) (by omega)),ih j t (fun i le => h i (by omega))]
    rfl

private def sample (K h t : Nat) : Bool :=
  xor ((Rule30Window.row K t).testBit (K+t-h)) ((Rule30Window.row K t).testBit (K+h-t))

private def evaluate (h n t : Nat) : Bool :=
  let K := t+n+h
  let w := word (fun i => sample K h (t+i)) (n+1)
  (act w n).1.testBit 0

private theorem calc_spec (h n t : Nat) : evaluate h n t=action n (difference h) t := by
  unfold evaluate
  rw [act_bit]
  apply local_eq
  intro i hi
  simp only [Nat.zero_add,word_bit,decide_eq_true (by omega : i<n+1),Bool.true_and,sample,
    Rule30Window.row_testBit (t+n+h) (t+i) (by omega),difference,R,D]
  congr 2 <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem direct_terms :
     (action 511 (difference 529) 530=false ∧
       xor (action 510 (difference 530) 531) (action 510 (difference 530) 530)=true) ∧
     (action 1279 (difference 1297) 1298=false ∧
       xor (action 1278 (difference 1298) 1299) (action 1278 (difference 1298) 1298)=false) := by
  simp only [←calc_spec]
  decide +kernel

end Rule30Submission.ControlSeam
