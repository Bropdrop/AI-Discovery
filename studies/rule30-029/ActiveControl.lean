import Active
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.ActiveControl
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.MaskApex
open Rule30Submission.Diamond

private theorem physical (B k : Nat) :
    response (Interior.core B) (2^k) B 0 =
    xor (xor (cell (B+2^k) 0) (cell B 0))
      (xor (diag B k) (xor (cell B 1) (cell B (-1)))) := by
  have b:=Region.linear (Interior.core B) (outside B) (2^k) B 0
  have split : Q = fun t=>add (Interior.core B t) (outside B t) := by
    funext t x; by_cases h : |x|≤(t:Int)-B <;> simp [Interior.core,outside,add,h]
  rw [←split,exterior] at b
  have e:=telescope (2^k) B 0
  rw [power_echo,←specialize] at e
  simp only [ends,zero_sub,zero_add] at e
  rw [b] at e
  revert e
  exact (by decide : ∀ a b c d f g h u :Bool, xor a b=xor (xor d c)
    (xor u (xor f (xor (xor g h) (xor c d)))) →
    u=xor (xor a b) (xor f (xor g h))) _ _ _ _ _ _ _ _

private def sample (K t : Nat) (x : Int) := (Rule30Window.row K t).testBit ((K:Int)+x).toNat

private theorem sample_eq (K t : Nat) (x : Int) (age : t≤K) (site : -(K:Int)≤x) :
    sample K t x=cell t x := by
  rw [sample,Rule30Window.row_testBit _ _ age]; congr 1; omega

private def mirror (K B : Nat) : Nat → Bool
  | 0 => false
  | k+1 => xor (mirror K B k)
     (xor (sample K (B+2^k) (2^k:Nat)) (sample K (B+2^k) (-(2^k:Nat):Int)))

private theorem mirror_eq (K B k : Nat) (room : B+2^k≤K) : mirror K B k=diag B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ] at room
    change xor (mirror K B k) _=xor (diag B k) _
    rw [ih (by omega),sample_eq K (B+2^k) (2^k:Nat) (by omega) (by omega),
      sample_eq K (B+2^k) (-(2^k:Nat):Int) (by omega) (by omega)]

private def sparse (K B k : Nat) :=
  xor (xor (sample K (B+2^k) 0) (sample K B 0))
      (xor (mirror K B k) (xor (sample K B 1) (sample K B (-1))))

private theorem sparse_eq (K B k : Nat) (room : B+2^k≤K) :
    sparse K B k=response (Interior.core B) (2^k) B 0 := by
  have := Nat.two_pow_pos k
  rw [physical]
  rw [sparse,mirror_eq _ _ _ room,sample_eq _ _ 0 room (by omega),
    sample_eq K B 0 (by omega) (by omega),sample_eq K B 1 (by omega) (by omega),
    sample_eq K B (-1) (by omega) (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The first co-terminal triple at dyadic divisor 256 consists of three
    genuinely active coefficients and three zero singleton readouts. -/
theorem triple :
    response (Active.thirdSource (18+5376) 8) (2^8*(3*7)) 0 0=false ∧
    response (Active.thirdSource (18+4608) 9) (2^9*(3*3)) 0 0=false ∧
    response (Active.thirdSource (18+3072) 10) (2^10*(3*1)) 0 0=false := by
  rw [Active.actual_third _ _ _ (by decide),Active.actual_third _ _ _ (by decide),
    Active.actual_third _ _ _ (by decide)]
  change response (Interior.core 5906) (2^8) 5906 0=false ∧
    response (Interior.core 5650) (2^9) 5650 0=false ∧
    response (Interior.core 5138) (2^10) 5138 0=false
  rw [←sparse_eq 6162 5906 8 (by decide),←sparse_eq 6162 5650 9 (by decide),
    ←sparse_eq 6162 5138 10 (by decide)]
  decide +kernel

end Rule30Submission.ActiveControl
