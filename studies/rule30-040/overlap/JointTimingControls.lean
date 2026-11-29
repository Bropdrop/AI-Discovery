import JointTiming
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.JointTimingControls
open Ruliology.CellularAutomata Rule30Jen Rule30Realization JointTiming

/-- Six bits in display order: center at launch, next center, eastern sites
one and two at launch, western site minus two at launch, and center two ticks later. -/
def reading (F : Nat→Int→Bool) (t : Nat) : Nat :=
  32 * (F t 0).toNat + 16 * (F (t+1) 0).toNat + 8 * (F t 1).toNat +
  4 * (F t 2).toNat + 2 * (F t (-2)).toNat + (F (t+2) 0).toNat

def visits (F : Nat→Int→Bool) (a P : Nat) : List Nat :=
  List.ofFn fun i : Fin 4=>reading F (a+i.val*P)

private def packed (t : Nat) (p : Int) := (Rule30Window.row 300 t).testBit (300+p).toNat

private theorem correctly (t : Nat) (p : Int) (bound : t≤300) (left : -300≤p) :
    cell t p=packed t p := by
  unfold packed
  rw [Rule30Window.row_testBit 300 t bound]
  exact congrArg (cell t) (by omega)

private theorem evaluate (a P : Nat) (bound : a+3*P+2≤300) :
    visits cell a P=visits packed a P := by
  unfold visits
  congr 1
  funext i
  have lt : i.val*P≤3*P:=Nat.mul_le_mul_right P (by omega)
  simp only [reading]
  rw [correctly (a+i.val*P) 0 (by omega) (by decide),correctly (a+i.val*P+1) 0 (by omega) (by decide),
      correctly (a+i.val*P) 1 (by omega) (by decide),correctly (a+i.val*P) 2 (by omega) (by decide),
      correctly (a+i.val*P) (-2) (by omega) (by decide),correctly (a+i.val*P+2) 0 (by omega) (by decide)]

set_option maxRecDepth 8000 in
/-- Both outcomes occur on the exact centered singleton. At ages 16,37,58,79
the east covers all four words and even west parity forces a center difference.
At ages 292,293,294,295 all four words occur with odd west parity and the
visits agree at each of the first three center readings. -/
theorem singleton_squares :
    visits cell 16 21=[0b100110,0b100011,0b101101,0b101001] ∧
    visits cell 292 1=[0b000000,0b000110,0b001100,0b001000] := by
  rw [evaluate 16 21 (by decide),evaluate 292 1 (by decide)]
  decide +kernel

private def linear (x : Int→Bool) (p : Int) := xor (xor (x (p-1)) (x p)) (x (p+1))

/-- Finite symmetric Rule 150 seeds with arbitrary eastern word. -/
def reflected (e : Pair) (p : Int) :=
  if p = -1 ∨ p = 1 then e.1 else if p = -2 ∨ p = 2 then e.2 else false

/-- All four Rule 150 seeds agree on all three center samples, even though
their western depth-two parity is even and the eastern two-bit words form
the full Boolean square. The white-phase obstruction uses Rule 30's nonlinearity. -/
theorem rule150_squares : ∀ e : Pair,
    (reflected e 1,reflected e 2)=e ∧ reflected e (-2)=e.2 ∧ reflected e 0=false ∧
    linear (reflected e) 0=false ∧ linear (linear (reflected e)) 0=false := by
  decide +kernel

end Rule30Submission.JointTimingControls
