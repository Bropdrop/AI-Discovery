import Scaling
namespace Rule30Submission.SparseScaling
/-- Four coefficients ordered from west to east. This is the transpose
of the west-edge update when the older row is outside the four-site strip. -/
def pullFour (x : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (xor (xor x.1 x.2.1) x.2.2.1, xor x.2.2.1 x.2.2.2, x.2.2.2,x.2.2.2)

theorem edge_cycle (k : ℕ) :
    (pullFour^[2*k+2]) (false,true,false,true)=(true,false,true,true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+2=2+(2*k+2) by omega,Function.iterate_add_apply,ih]
    rfl
end Rule30Submission.SparseScaling
