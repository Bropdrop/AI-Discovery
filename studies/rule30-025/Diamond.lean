import PeriodEcho
namespace Rule30Submission.Diamond
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory

open Rule30Submission.PeriodEcho

def ends (d t : Nat) (x : Int) := xor (cell t (x-d)) (cell t (x+d))

-- Every input to this recurrence is an actual adjacent-black bond, at age t or later.
def bonds : Nat → Nat → Int → Bool
  | 0, _, _ => false
  | 1, t, x => Q t x
  | n+2, t, x => xor (xor (xor (bonds (n+1) (t+1) x) (bonds (n+1) t x))
      (bonds n t x)) (xor (Q t (x-(n+1:Nat))) (Q t (x+(n+1:Nat))))

private theorem tick (t : Nat) (x : Int) :
    cell (t+1) x=xor (three (cell t (x-1)) (cell t x) (cell t (x+1))) (Q t x) := by
  exact (by decide : ∀ l c r : Bool, rule l c r=xor (three l c r) (c && r)) _ _ _

private theorem step (n t : Nat) (x : Int) :
    xor (xor (ends (n+1) (t+1) x) (ends (n+1) t x)) (ends n t x) =
      xor (ends (n+2) t x) (xor (Q t (x-(n+1:Nat))) (Q t (x+(n+1:Nat)))) := by
  simp only [ends,tick,three,
    show x-(n+1:Nat)-1=x-(n+2:Nat) by omega,
    show x-(n+1:Nat)+1=x-n by omega,
    show x+(n+1:Nat)-1=x+n by omega,
    show x+(n+1:Nat)+1=x+(n+2:Nat) by omega]
  exact (by decide : ∀ a b c d e f u v : Bool,
    xor (xor (xor (xor (xor a (xor b c)) u) (xor (xor d (xor e f)) v)) (xor b e)) (xor c d) =
    xor (xor a f) (xor u v)) _ _ _ _ _ _ _ _


theorem telescope (d t : Nat) (x : Int) :
    echo d (fun s => cell s x) t = xor (ends d t x) (bonds d t x) := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => simp [ends,echo,bonds]
  | one =>
    rw [echo,tick]
    simp [three,ends,bonds,Bool.xor_left_comm,Bool.xor_comm]
  | more n ih jh =>
    rw [echo,jh,jh,ih,bonds]
    have e := step n t x
    generalize ends (n+1) (t+1) x=a at *; generalize ends (n+1) t x=b at *
    generalize ends n t x=c at *; generalize ends (n+2) t x=d at *
    generalize xor (Q t (x-(n+1:Nat))) (Q t (x+(n+1:Nat)))=s at *
    generalize bonds (n+1) (t+1) x=f; generalize bonds (n+1) t x=g; generalize bonds n t x=h
    revert e
    exact (by decide : ∀ a b c d s f g h : Bool, xor (xor a b) c=xor d s →
      xor (xor (xor a f) (xor b g)) (xor c h)=xor d (xor (xor (xor f g) h) s)) _ _ _ _ _ _ _ _

end Rule30Submission.Diamond
