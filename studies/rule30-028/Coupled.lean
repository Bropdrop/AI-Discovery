import Order
import MaskJoined

namespace Rule30Submission.Coupled
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Diamond Rule30Submission.Scale
open Rule30Submission.NestTransfer Rule30Submission.MaskJoined

def sampled (A r n : Nat) (x : Int) := cell (A+2^r*n) (((2^r:Nat):Int)*x)
def forcing (A r : Nat) := compress r (actual A)

theorem sampled_child (A r n : Nat) (x : Int) :
    sampled A (r+1) n x=sampled A r (2*n) (2*x) := by
  simp only [sampled,pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

theorem forcing_child (A r n : Nat) (x : Int) :
    forcing A (r+1) n x=xor (forcing A r (2*n+1) (2*x)) (L (forcing A r (2*n)) (2*x)) := by
  simpa only [forcing,compress,effective,Nat.zero_add,zero_add] using block (forcing A r) (2*n) (2*x)

/-- At every scale the same pair of fields closes under one step; the
    forcing component comes from the original singleton's quadratic products. -/
theorem tick (A r n : Nat) (x : Int) :
    sampled A r (n+1) x=xor (L (sampled A r n) x) (forcing A r n x) := by
  let p:=2^r
  let t:=A+p*n
  let z: Int:=(p:Int)*x
  have h:=Diamond.telescope (2^r) t z
  rw [power_echo] at h
  have a : forcing A r n x=bonds p t z := (sample A r n x).trans (specialize _ _ _)
  change cell (A+p*(n+1)) z=xor (three (cell t ((p:Int)*(x-1))) (cell t z) (cell t ((p:Int)*(x+1)))) _
  rw [a,show A+p*(n+1)=t+p by dsimp [t]; ring,show (p:Int)*(x-1)=z-p by dsimp [z]; ring,
    show (p:Int)*(x+1)=z+p by dsimp [z]; ring]
  change xor (cell (t+p) z) (cell t z)=xor (xor (cell t (z-p)) (cell t (z+p))) (bonds p t z) at h
  exact (by decide : ∀ a b c d e : Bool,xor a c=xor (xor b d) e → a=xor (three b c d) e)
    _ _ _ _ _ h

-- Fix one physical restart and one original width. Each intermediate level
-- sees its two physical endpoint values, in order, and its own true forcing.
theorem every_level (r m : Nat) (wide : 256≤2^r*m) (phase : 256∣2^r*m) (j : Nat) (level : j≤r) :
    let w := 2^(r-j)*m
    let A := 18+2^r*m
    sampled A j 0 (-(w:Int))=true ∧ sampled A j 0 (w:Int)=false ∧
    response (Interior.core A) (2^r*m) A 0 =
      xor (response (MaskFlux.mask (forcing A j)) w 0 0)
        (response (MaskFlux.edge (MaskTower.flux MaskFlux.outR j (actual A))
                      (MaskTower.flux MaskFlux.outL j (actual A))) w 0 0) := by
  dsimp only
  have size : 2^j*(2^(r-j)*m)=2^r*m := by
    rw [←Nat.mul_assoc,←pow_add,show j+(r-j)=r by omega]
  have sInt : ((2^j:Nat):Int)*((2^(r-j)*m:Nat):Int)=((2^r*m:Nat):Int) := by exact_mod_cast size
  have h:=Order.ordered (2^r*m) wide phase
  have readout:=MaskJoined.actual_core j (2^(r-j)*m) (18+2^r*m)
  rw [size] at readout
  simp only [sampled,Nat.mul_zero,Nat.add_zero,mul_neg,sInt]
  exact ⟨h.1,h.2,readout⟩

end Rule30Submission.Coupled
