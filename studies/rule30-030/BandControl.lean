import BandCover
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.BandControl
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.MovingEval Rule30Submission.Sieve Rule30Submission.Scale

private def packed (K t : Nat) (x : Int) := (Rule30Window.row K t).testBit ((K:Int)+x).toNat

private theorem cell_eq (K t : Nat) (x : Int) (room : t≤K) (left_ : -(K:Int)≤x) :
    packed K t x=cell t x := by
  rw [packed,Rule30Window.row_testBit _ _ room]; congr 1; omega

private def pair (K t h : Nat) := xor (packed K t h) (packed K t (-(h:Int)))

private theorem pair_eq (K t h : Nat) (time : t≤K) (site : h≤K) :
    bit (pair K t h)=Band.mirror t h := by
  rw [pair,cell_eq K t _ time (by omega),cell_eq K t _ time (by omega)]
  unfold Band.mirror
  exact (by decide : ∀ a b : Bool, bit (xor a b)=bit a+bit b) _ _

private def taps (K t h : Nat) : Nat → Bool
  | 0 => false
  | r+1 => xor (taps K t h r) (xor (pair K t h) (pair K (t+2^r) (h+2^r)))

private theorem taps_eq (K t h r : Nat) (time : t+2^r≤K) (site : h+2^r≤K) :
    bit (taps K t h r)=Band.diagonal r t h := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have a := Nat.two_pow_pos r
    rw [Nat.pow_succ] at time site
    simp only [taps,Band.diagonal,
      (by decide : ∀ a b : Bool, bit (xor a b)=bit a+bit b),ih (by omega) (by omega),
      pair_eq _ _ _ (by omega : t≤K) (by omega : h≤K),
      pair_eq _ _ _ (by omega : t+2^r≤K) (by omega : h+2^r≤K),Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_assoc]

private def eval (A r : Nat) :=
  let p:=2^r
  let t:=A+p
  let K:=t+p
  xor (xor (pair K t (p+1)) (taps K t p r)) (xor (pair K t p) (pair K K p))

private theorem agrees (A r k : Nat) :
    bit (response (BandCover.source A (2^r)) (2^r*(6*k+3)) A 0)=bit (eval A r) := by
  rw [BandCover.complete]
  let p : Nat:=2^r
  let t:=A+p
  let K:=t+p
  have hp : 0<p := Nat.two_pow_pos r
  change _=bit (xor (xor (pair K t (p+1)) (taps K t p r)) (xor (pair K t p) (pair K K p)))
  simp only [(by decide : ∀ a b : Bool,bit (xor a b)=bit a+bit b),
    pair_eq K t (p+1) (by omega) (by dsimp [K,t]; omega),taps_eq K t p r le_rfl (by dsimp [K,t,p]; omega),
    pair_eq K t p (by omega) (by dsimp [K,t]; omega),pair_eq K K p le_rfl (by dsimp [K,t]; omega),add_assoc]
  simp only [K,t,p,Nat.add_assoc]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- At fixed p=256 and with the true restart A=d+18 on 256-aligned widths,
    the complete second band takes both parity values. -/
theorem both_values : response (BandCover.source 786 256) 768 786 0=false ∧
    response (BandCover.source 3858 256) 3840 3858 0=true := by
  have zero := agrees 786 8 0
  have one := agrees 3858 8 2
  have a : eval 786 8=false := by decide +kernel
  have b : eval 3858 8=true := by decide +kernel
  rw [a] at zero; rw [b] at one
  exact ⟨(by decide : ∀ c : Bool,bit c=bit false → c=false) _ zero,
    (by decide : ∀ c : Bool,bit c=bit true → c=true) _ one⟩

end Rule30Submission.BandControl
