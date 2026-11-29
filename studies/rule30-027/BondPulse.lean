import Region

namespace Rule30Submission.BondPulse
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.Scale

-- Compare two genuine evolutions from age A onward. Only the comparison row's
-- center is changed at elapsed time zero. The experiment also makes sense at A=0.
def altered (A : Nat) : Nat → Field
  | 0 => fun x => xor (cell A x) (decide (x=0))
  | n+1 => fun x => rule (altered A n (x-1)) (altered A n x) (altered A n (x+1))

def delta (A n : Nat) (x : Int) := xor (altered A n x) (cell (A+n) x)
def change (A n : Nat) (x : Int) := xor (altered A n x && altered A n (x+1)) (Q (A+n) x)
def front (A n : Nat) := delta A n (-(n:Int))
def exterior (A n : Nat) := change A n (-(n:Int)-1)

private theorem tick (A n : Nat) (x : Int) :
    cell (A+(n+1)) x=rule (cell (A+n) (x-1)) (cell (A+n) x) (cell (A+n) (x+1)) := by
  rw [show A+(n+1)=A+n+1 by omega]; rfl

private theorem outside (A n : Nat) (x : Int) (h : x < -(n:Int) ∨ (n:Int)<x) :
    altered A n x=cell (A+n) x := by
  induction n generalizing x with
  | zero => simp [altered,show x≠0 by omega]
  | succ n ih => simp only [altered,tick,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]

theorem boundary_laws (A n : Nat) :
    exterior A n = (cell (A+n) (-(n:Int)-1) && front A n) ∧
    front A (n+1) = (!cell (A+n) (-(n:Int)-1) && front A n) := by
  constructor
  · simp only [exterior,change,Q,sub_add_cancel,outside A n (-(n:Int)-1) (by omega),front,delta]
    cases cell (A+n) (-(n:Int)-1) <;> simp
  · unfold front delta
    simp only [altered,tick,show -((n+1:Nat):Int)= -(n:Int)-1 by omega,sub_add_cancel,
      outside A n (-(n:Int)-1-1) (by omega),outside A n (-(n:Int)-1) (by omega)]
    exact (by decide : ∀ a b c d : Bool,
      xor (rule a b c) (rule a b d)=(!b && xor c d)) _ _ _ _

theorem loss (A n : Nat) : exterior A n = xor (front A n) (front A (n+1)) := by
  rw [(boundary_laws A n).1,(boundary_laws A n).2]
  cases cell (A+n) (-(n:Int)-1) <;> cases front A n <;> rfl

private theorem stays_off (A n k : Nat) (h : front A n=false) : front A (n+k)=false := by
  induction k with
  | zero => exact h
  | succ k ih => rw [show n+(k+1)=n+k+1 by omega,(boundary_laws A (n+k)).2,ih,Bool.and_false]

theorem unique_exterior (A n m : Nat) (hit : exterior A n=true) (later : n<m) :
    exterior A m=false := by
  have e := (boundary_laws A n).1
  rw [hit,eq_comm] at e
  have closed := (Bool.and_eq_true_iff.mp e).1
  have off := (boundary_laws A n).2
  rw [closed] at off
  have z : front A (n+1)=false := off
  rw [(boundary_laws A m).1,show m=(n+1)+(m-(n+1)) by omega,
      stays_off A (n+1) _ z,Bool.and_false]

private theorem right_bit (A n : Nat) : delta A n (n:Int)=true := by
  induction n with
  | zero => simp [delta,altered]
  | succ n ih =>
    unfold delta at *
    simp only [altered,tick,show ((n+1:Nat):Int)-1=(n:Int) by omega,
      outside A n ((n+1:Nat):Int) (by omega),outside A n (((n+1:Nat):Int)+1) (by omega)]
    exact (by decide : ∀ a b c d : Bool, xor a b=true →
      xor (rule a c d) (rule b c d)=true) _ _ _ _ ih

theorem right_bond (A n : Nat) : change A n (n:Int)=cell (A+n) ((n:Int)+1) := by
  have e := right_bit A n
  unfold change Q
  rw [outside A n ((n:Int)+1) (by omega)]
  exact (by decide : ∀ a b c : Bool, xor a b=true → xor (a && c) (b && c)=c) _ _ _ e

def inner (A n : Nat) : Field := fun x =>
  if -(n:Int)≤x ∧ x≤n then change A n x else false

def pulse (A n : Nat) : Field := fun x =>
  decide (x= -(n:Int)-1) && exterior A n

theorem partition (A n : Nat) (x : Int) :
    change A n x=xor (inner A n x) (pulse A n x) := by
  by_cases h : -(n:Int)≤x ∧ x≤n
  · simp only [inner,pulse,ite_eq_left h,decide_eq_false (by omega : x≠ -(n:Int)-1),
      Bool.false_and,Bool.xor_false]
  by_cases e : x= -(n:Int)-1
  · rw [inner,ite_eq_right h,pulse,decide_eq_true e,Bool.true_and,Bool.false_xor,e,exterior]
  · simp only [inner,pulse,ite_eq_right h,decide_eq_false e,Bool.false_and,Bool.false_xor]
    rw [change,outside A n x (by omega),outside A n (x+1) (by omega),Q,Bool.xor_self]

theorem central_response (A d : Nat) :
    response (change A) d 0 0 =
      xor (response (inner A) d 0 0) (response (pulse A) d 0 0) := by
  have h : change A=fun n => add (inner A n) (pulse A n) := by
    funext n x; exact partition _ _ _
  rw [h,Rule30Submission.Region.linear]

end Rule30Submission.BondPulse
