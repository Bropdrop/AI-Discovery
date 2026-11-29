import NestTransfer

namespace Rule30Submission.MaskPhysical
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.SourceMemory
open Rule30Submission.Diamond Rule30Submission.PeriodEcho Rule30Submission.Scale

def shift (right : Bool) (x : Int) (d : Nat) := if right then x+(d:Int) else x-(d:Int)

/-- Sum the successive outward-adjacent dyadic source cones, all with the
    same initial age S and touching the same spatial boundary b. -/
def cones (side : Bool) (r S : Nat) (b : Int) :=
  parity (fun k=>response Q (2^k) S (shift side b (2^k))) r

/-- Each temporal term lies on the single diagonal through the boundary point. -/
def samples (side : Bool) (r S : Nat) (b : Int) :=
  parity (fun k=>xor (cell (S+2^k) (shift side b (2^k))) (cell S b)) r

private theorem cone (side : Bool) (k S : Nat) (b : Int) :
    response Q (2^k) S (shift side b (2^k)) =
      xor (xor (cell (S+2^k) (shift side b (2^k))) (cell S b))
        (xor (cell S (shift side b (2^k))) (cell S (shift side b (2^(k+1))))) := by
  have eq := telescope (2^k) S (shift side b (2^k))
  rw [power_echo,←specialize] at eq
  simp only [ends] at eq
  cases side <;> simp only [shift,Bool.false_eq_true,ite_false,ite_true] at eq ⊢
  · rw [show b-(2^k:Nat)+(↑(2^k:Nat))=b by omega,
      show b-(2^k:Nat)-(2^k:Nat)=b-(2^(k+1):Nat) by rw [Nat.pow_succ]; push_cast; ring] at eq
    exact (by decide : ∀ a b c d y : Bool, xor a c=xor (xor d b) y →
      y=xor (xor a b) (xor c d)) _ _ _ _ _ eq
  · rw [show b+(2^k:Nat)-(2^k:Nat)=b by omega,
      show b+(2^k:Nat)+(2^k:Nat)=b+(2^(k+1):Nat) by rw [Nat.pow_succ]; push_cast; ring] at eq
    exact (by decide : ∀ a b c d y : Bool, xor a c=xor (xor b d) y →
      y=xor (xor a b) (xor c d)) _ _ _ _ _ eq

/-- All intermediate spatial endpoint contributions disappear exactly.
    Genuine diagonal samples are the only remaining dynamical quantities. -/
theorem telescope_flux (side : Bool) (r S : Nat) (b : Int) :
    cones side r S b = xor (samples side r S b)
      (xor (cell S (shift side b 1)) (cell S (shift side b (2^r)))) := by
  induction r with
  | zero => simp [cones,samples,parity]
  | succ r ih =>
    change xor (cones side r S b) (response Q (2^r) S (shift side b (2^r))) =
      xor (xor (samples side r S b) (xor (cell (S+2^r) (shift side b (2^r))) (cell S b))) _
    rw [ih,cone]
    exact (by decide : ∀ a b c d e : Bool, xor (xor a (xor b c)) (xor d (xor c e)) =
      xor (xor a d) (xor b e)) _ _ _ _ _

end Rule30Submission.MaskPhysical
