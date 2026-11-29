import MaskJoined

namespace Rule30Submission.MaskApex
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.SourceMemory
open Rule30Submission.Scale Rule30Submission.NestTransfer Rule30Submission.MaskTower
open Rule30Submission.MaskFlux Rule30Submission.MaskPhysical Rule30Submission.MaskJoined

def diag (A r : Nat) := parity (fun k =>
  xor (cell (A+2^k) (2^k:Nat)) (cell (A+2^k) (-(2^k:Nat):Int))) r

private theorem pair_samples (A r : Nat) :
    xor (samples true r A 0) (samples false r A 0)=diag A r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [diag,samples,parity,shift,Bool.false_eq_true,ite_false,ite_true,zero_add,zero_sub] at ih ⊢
    rw [←ih]
    exact (by decide : ∀ a b c d e : Bool, xor (xor a (xor b c)) (xor d (xor e c)) =
      xor (xor a d) (xor b e)) _ _ _ _ _

theorem apex (A r : Nat) :
    xor (flux outR r (actual A) 0) (flux outL r (actual A) 0) =
      xor (diag A r)
        (xor (xor (cell A 1) (cell A (-1)))
             (xor (cell A (2^r:Nat)) (cell A (-(2^r:Nat):Int)))) := by
  have a := physical_flux true r A 0
  have b := physical_flux false r A 0
  simp only [ext,cut,shift,Bool.false_eq_true,ite_false,ite_true,Nat.mul_zero,
    Nat.add_zero,Int.natCast_zero,Int.natCast_one,neg_zero,zero_add,zero_sub] at a b
  rw [a,b,←pair_samples]
  exact (by decide : ∀ a b c d e f : Bool, xor (xor a (xor b c)) (xor d (xor e f)) =
    xor (xor a d) (xor (xor b e) (xor c f))) _ _ _ _ _ _

def outside (A t : Nat) (x : Int) :=
  if |x|≤(t:Int)-A then false else Q t x

/-- At width p=2^r the entire exterior source readout requires only the two
    moving diagonals at r dyadic ages and four sites at the starting age. -/
theorem exterior (A r : Nat) :
    response (outside A) (2^r) A 0 =
      xor (diag A r)
        (xor (xor (cell A 1) (cell A (-1)))
             (xor (cell A (2^r:Nat)) (cell A (-(2^r:Nat):Int)))) := by
  have a := actual_core r 1 A
  have h := MaskJoined.sample A r 0 0
  simp only [mul_zero,Nat.add_zero] at h
  simp only [Nat.mul_one,response,mask,abs_zero,Int.natCast_zero,le_refl,ite_true,edge,decide_true,
    Bool.true_and,Int.neg_zero,h] at a
  have split : Q=fun t=>add (Interior.core A t) (outside A t) := by
    funext t x; by_cases k : |x|≤(t:Int)-A <;> simp [Interior.core,outside,add,k]
  have lin := Region.linear (Interior.core A) (outside A) (2^r) A 0
  rw [←split] at lin
  rw [←apex A r]
  exact (by decide : ∀ q c e v : Bool, c=xor q v → q=xor c e → e=v) _ _ _ _ a lin

end Rule30Submission.MaskApex
