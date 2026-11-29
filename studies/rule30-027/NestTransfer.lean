import Stride
import NestBond

namespace Rule30Submission.NestTransfer
open Rule30Submission.SourceMemory Rule30Submission.PeriodEcho Rule30Submission.Scale

/-- Compression of two fine time steps to a single spacetime lattice coset. -/
def effective (q : Nat→Field) (A : Nat) (c : Int) (n : Nat) (x : Int) : Bool :=
  response q 2 (A+2*n) (c+2*x)

theorem block (q : Nat→Field) (t : Nat) (x : Int) :
    response q 2 t x=xor (q (t+1) x) (L (q t) x) := by
  simp [response,L,three,Bool.xor_left_comm,Bool.xor_comm]

/-- Renormalization of the entire source response, including every intermediate emission. -/
theorem transfer (q : Nat→Field) (A : Nat) (c : Int) (d t : Nat) (x : Int) :
    response q (2*d) (A+2*t) (c+2*x)=response (effective q A c) d t x := by
  induction d using Nat.twoStepInduction generalizing t x with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    rw [show 2*(n+2)=2*n+2*2 by omega,Stride.arbitrary,
        show 2*n+2=2*(n+1) by omega,
        show echo 2 (fun s => response q (2*(n+1)) s (c+2*x)) (A+2*t) =
          xor (response q (2*(n+1)) (A+2*t+2) (c+2*x)) (response q (2*(n+1)) (A+2*t) (c+2*x)) from
          (power_echo 1 _ _),show A+2*t+2=A+2*(t+1) by omega,jh,jh,ih]
    conv_rhs => rw [response]
    simp only [effective,
      show (c+2*x)-((2*(n+1):Nat):Int)=c+2*(x-(n+1:Nat)) by omega,
      show (c+2*x)+((2*(n+1):Nat):Int)=c+2*(x+(n+1:Nat)) by omega]

/-- Repeated exact compression. The successive effective sources can be
    computed locally on the coarse lattice, retaining cancellations inside every block. -/
def compress : Nat → (Nat→Field) → Nat → Field
  | 0, q => q
  | r+1, q => effective (compress r q) 0 0

theorem tower (r : Nat) (q : Nat→Field) (d t : Nat) (x : Int) :
    response q (2^r*d) (2^r*t) (((2^r:Nat):Int)*x)=
      response (compress r q) d t x := by
  induction r generalizing d t x with
  | zero => simp [compress]
  | succ r ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,
      show ((2^r*2:Nat):Int)*x=((2^r:Nat):Int)*(2*x) by push_cast; ring,ih]
    simpa only [Nat.zero_add,zero_add,compress] using
      (transfer (compress r q) 0 0 d t x)

/-- On the actual singleton, every two-tick block in the entire reduced
    response uses the four-bit selector on one genuine row. -/
theorem nonlinear (A : Nat) (c : Int) (d t : Nat) (x : Int) :
    response Q (2*d) (A+2*t) (c+2*x) =
    response (fun s y =>
      let u := Ruliology.CellularAutomata.Rule30Jen.cell (A+2*s)
      let z := c+2*y
      NestBond.gate (u (z-1)) (u z) (u (z+1)) (u (z+2))) d t x := by
  rw [transfer]
  congr 1
  funext s y
  exact NestBond.actual _ _

end Rule30Submission.NestTransfer
