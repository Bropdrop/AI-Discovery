import Scale

namespace Rule30Submission.NestEcho
open Rule30Submission.PeriodEcho Rule30Submission.Scale

private theorem step (d : Nat) (f : Nat → Bool) (u : Nat) :
    echo (2*(d+2)) f u = xor (xor (echo (2*(d+1)) f (u+2)) (echo (2*(d+1)) f u))
      (echo (2*d) f u) := by
  have eq := product 2 (2*d) f u
  rw [show 2+2*d=2*(d+1) by omega,show 2*2+2*d=2*(d+2) by omega] at eq
  have two (g : Nat → Bool) : echo 2 g u=xor (g (u+2)) (g u) := power_echo 1 g u
  rw [two] at eq
  rw [eq]; simp

/-- Dyadic width doubling takes only the times in one parity class. -/
theorem double_at (d : Nat) (f : Nat → Bool) (t n : Nat) :
    echo (2*d) f (t+2*n)=echo d (fun u => f (t+2*u)) n := by
  induction d using Nat.twoStepInduction generalizing n with
  | zero => rfl
  | one =>
    rw [show 2*1=2^1 by decide,power_echo]
    change xor (f (t+2*n+2)) (f (t+2*n))=xor (f (t+2*(n+1))) (f (t+2*n))
    rw [show t+2*n+2=t+2*(n+1) by omega]
  | more d ih jh =>
    rw [step,show t+2*n+2=t+2*(n+1) by omega,jh,jh,ih]
    rfl

theorem double (d : Nat) (f : Nat → Bool) (t : Nat) :
    echo (2*d) f t=echo d (fun u => f (t+2*u)) 0 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using double_at d f t 0

end Rule30Submission.NestEcho
