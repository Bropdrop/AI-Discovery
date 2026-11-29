import TileBoundary

namespace Rule30Submission.StripClock
open Rule30Submission.Sieve Rule30Submission.TileBoundary Rule30Submission.MovingEval
open Rule30Submission.SourceMemory

private theorem halve (n t : Nat) : (state (2*n,t)).1=(state (n,t/2)).1 := by
  by_cases even : t%2=0
  · have h := congrArg Prod.fst (refine .ee (n,t/2))
    change (state (2*n,2*(t/2))).1=(state (n,t/2)).1 at h
    rwa [show 2*(t/2)=t by omega] at h
  · have h := congrArg Prod.fst (refine .eo (n,t/2))
    change (state (2*n,2*(t/2)+1)).1=(state (n,t/2)).1 at h
    rwa [show 2*(t/2)+1=t by omega] at h

/-- At depth divisible by p=2^r the first Sieve lane remains constant
    throughout each aligned p-tick block, including both endpoints. -/
theorem hold (r D s j : Nat) (hj : j<2^r) :
    (state (2^r*D,2^r*s+j)).1=(state (D,s)).1 := by
  induction r generalizing j with
  | zero => simp [show j=0 by omega]
  | succ r ih =>
    have a (v : Nat) : 2^(r+1)*v=2*(2^r*v) := by rw [pow_succ']; ring
    rw [a D,a s,halve,show (2*(2^r*s)+j)/2=2^r*s+j/2 by omega]
    apply ih
    rw [Nat.pow_succ] at hj; omega

private theorem sum_run (r : Nat) (u : Grid) (t : Nat) (x : Int) :
    (∑ j ∈ Finset.range (2^r), u (t+j) x)=TileBoundary.run r u t x := by
  induction r generalizing t with
  | zero => simp [TileBoundary.run]
  | succ r ih =>
    rw [show 2^(r+1)=2^r+2^r by rw [Nat.pow_succ]; omega,Finset.sum_range_add,ih,TileBoundary.run]
    simp only [←Nat.add_assoc,ih]

/-- Exact stationary-center contribution from all genuine quadratic
    emissions in the p-tick block. Source ages are absolute, weights elapsed. -/
theorem sum_center (A r D s : Nat) :
    (∑ j ∈ Finset.range (2^r),
      (state (2^r*D,2^r*s+j)).1 * bit (Q (A+(2^r*s+j)) 0)) =
    (state (D,s)).1 * TileBoundary.run r (fun t _ => bit (Q (A+t) 0)) (2^r*s) 0 := by
  rw [←sum_run,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hold r D s j (Finset.mem_range.mp hj)]

end Rule30Submission.StripClock
