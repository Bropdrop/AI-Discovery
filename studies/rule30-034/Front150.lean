import R033

namespace Rule30Submission.Front150
open SourceMemory Blocks

private theorem two (f : Field) (t : Nat) (x : Int) :
    run f (t+2) x = three (run f t (x-2)) (run f t x) (run f t (x+2)) := by
  simp only [run,L,three,show x-1-1=x-2 by omega,show x+1+1=x+2 by omega,
    sub_add_cancel,add_sub_cancel_right]
  simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem grid (t : Nat) (x : Int) :
    run (point 0) (2*t) (2*x)=run (point 0) t x ∧
    run (point 0) (2*t) (2*x+1)=false := by
  induction t generalizing x with
  | zero =>
    simp [point,run,show 2*x=0 ↔ x=0 by omega,show 2*x+1≠0 by omega]
  | succ t ih =>
    rw [show 2*(t+1)=2*t+2 by omega,two,two,
      show 2*x-2=2*(x-1) by omega,show 2*x+2=2*(x+1) by omega,
      show 2*x+1-2=2*(x-1)+1 by omega,show 2*x+1+2=2*(x+1)+1 by omega,
      (ih (x-1)).1,(ih x).1,(ih (x+1)).1,
      (ih (x-1)).2,(ih x).2,(ih (x+1)).2]
    exact ⟨rfl,rfl⟩

private theorem black (t : Nat) : run (point 0) t 0=true := by
  have sym : mirror (point 0) := by intro x; simp [point]
  rw [mirror_center _ sym]; rfl

def neighbor (t : Nat) : Bool := run (point 0) t 1

/-- The actual singleton Rule 150 nearest neighbor is the period-doubling
sequence. The ordinary center is black at every age. -/
theorem recursion (t : Nat) : neighbor (2*t)=false ∧ neighbor (2*t+1)= !neighbor t := by
  constructor
  · exact (grid t 0).2
  · change three (run (point 0) (2*t) 0) (run (point 0) (2*t) 1)
      (run (point 0) (2*t) 2)= !neighbor t
    have odd : run (point 0) (2*t) 1=false := (grid t 0).2
    have even : run (point 0) (2*t) 2=neighbor t := (grid t 1).1
    rw [black,odd,even]
    cases neighbor t <;> rfl

private theorem interior (k m i : Nat) (inside : i+1<2^k) :
    neighbor (m*2^k+i)=neighbor i := by
  induction k generalizing i with
  | zero => simp at inside
  | succ k ih =>
    rw [pow_succ] at inside ⊢
    rcases Nat.mod_two_eq_zero_or_one i with l | r
    · have e : i=2*(i/2) := by omega
      rw [show m*(2^k*2)+i=2*(m*2^k+i/2) by rw [e]; ring_nf; omega,
        (recursion _).1,e,(recursion _).1]
    · have e : i=2*(i/2)+1 := by omega
      rw [show m*(2^k*2)+i=2*(m*2^k+i/2)+1 by rw [e]; ring_nf; omega,
        (recursion _).2,ih _ (by omega)]
      conv_rhs => rw [e,(recursion _).2]

/-- The ages D-1 and 2D-1 differ at their nearest neighbor and agree at
every nonzero offset of absolute value less than D, for every D=2^k.
This control has exact singleton ancestry and a permanently black center. -/
theorem punctured (k : Nat) :
    let D := 2^k
    (∀ t, run (point 0) t 0=true) ∧
    neighbor (D-1)≠neighbor (2*D-1) ∧
    ∀ j, 0<j → j<D →
      neighbor (D-1-j)=neighbor (2*D-1-j) ∧
      neighbor (D-1+j)=neighbor (2*D-1+j) := by
  dsimp only
  have p := Nat.two_pow_pos k
  refine ⟨black,?_,?_⟩
  · rw [show 2*2^k-1=2*(2^k-1)+1 by omega,(recursion _).2]
    cases neighbor (2^k-1) <;> decide
  · intro j l h
    constructor
    · rw [show 2*2^k-1-j=1*2^k+(2^k-1-j) by omega,interior k 1 _ (by omega)]
    · rw [show 2^k-1+j=1*2^k+(j-1) by omega,
        show 2*2^k-1+j=2*2^k+(j-1) by omega,
        interior k 1 _ (by omega),interior k 2 _ (by omega)]

end Rule30Submission.Front150
