import WidthNineteen
import Ruliology.CellularAutomata.Rule30DrivenPrefix

namespace Rule30Submission.FastTick
open Ruliology.CellularAutomata Rule30GateTrap Rule30StripCertificates Rule30Ether
open Rule30Submission.WidthNineteen (row19)
open Rule30Submission.TrappedMorse (update)

def half (s : Nat) (l r : Bool) : Nat :=
  (Rule30DrivenPrefix.step l (s % 2^19 + r.toNat * 2^19)) % 2^19

private theorem low (s : Nat) (r : Bool) (j : Nat) (hj : j<19) :
    (s % 2^19 + r.toNat * 2^19).testBit j = s.testBit j := by
  have eq := Nat.testBit_mod_two_pow (s % 2^19 + r.toNat * 2^19) 19 j
  simp [hj,Nat.add_mod] at eq
  exact eq.symm.trans (by simpa [hj] using Nat.testBit_mod_two_pow s 19 j)

private theorem high (s : Nat) (r : Bool) :
    (s % 2^19 + r.toNat * 2^19).testBit 19 = r := by
  have h := Nat.mod_lt s (by decide : 0<2^19)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  cases r <;> simp

private theorem step_list (s : Nat) (l r : Bool) :
    lin3 (l :: (row19 s ++ [r])) = row19 (half s l r) := by
  let v := s%2^19 + r.toNat * 2^19
  let a := fun j : Nat => if j=0 then l else v.testBit (j-1)
  have pre : row19 s = seg (fun i => v.testBit i) 19 :=
    seg_congr 19 _ _ (fun i hi => (low s r i hi).symm)
  have ext : row19 s ++ [r] = seg (fun i => v.testBit i) 20 := by
    rw [show (20:Nat)=19+1 by decide,seg_succ,pre,show v.testBit 19=r from high s r]
  have full : l :: (row19 s ++ [r]) = seg a (19+2) := by
    rw [ext]; simp [seg,a]
  rw [full,lin3_seg]
  apply seg_congr
  intro i hi
  simp only [half,Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and,Rule30DrivenPrefix.step_bit]
  change _ = xor (if i=0 then l else v.testBit (i-1)) (v.testBit i || v.testBit (i+1))
  simp [a]

def double (s c : Nat) := half (half s false (c.testBit 0)) true (c.testBit 1)

theorem correct (s c : Nat) : update (row19 s) c = row19 (double s c) := by
  unfold update step2 double
  rw [step_list,step_list]

end Rule30Submission.FastTick
