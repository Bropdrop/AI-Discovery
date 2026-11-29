import MaskTower
import MaskPhysical
import Interior

namespace Rule30Submission.MaskJoined
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.SourceMemory
open Rule30Submission.Scale Rule30Submission.NestTransfer Rule30Submission.MaskTower
open Rule30Submission.MaskFlux Rule30Submission.MaskPhysical

def actual (A t : Nat) := Q (A+t)

theorem origin (A t : Nat) (x : Int) : mask (actual A) t x=Interior.core A (A+t) x := by
  simp [mask,actual,Interior.core]

private theorem later (q : Nat→Field) (A d s : Nat) (x : Int) :
    response (fun n=>q (A+n)) d s x=response q d (A+s) x := by
  induction d using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more k ih jh => simp [response,ih,jh,Nat.add_assoc]

/-- Each compressed sample of the real source equals a full genuine dyadic cone,
    in physical coordinates on the singleton's spacetime. -/
theorem sample (A r n : Nat) (x : Int) :
    compress r (actual A) n x=response Q (2^r) (A+2^r*n) (((2^r:Nat):Int)*x) := by
  have e := NestTransfer.tower r (actual A) 1 n x
  simp only [Nat.mul_one,response] at e
  exact e.symm.trans (later Q _ _ _ _)

def cut (right : Bool) (n : Nat) : Int := if right then (n:Int) else -(n:Int)

def ext (right : Bool) := if right then outR else outL

private theorem join (side : Bool) (r A t : Nat) :
    flux (ext side) r (actual A) t = cones side r (A+2^r*t) (cut side (2^r*t)) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    rw [flux,ih]
    simp only [cones,parity]
    have same : 2^(r+1)*t=2^r*(2*t) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [same,Bool.xor_comm]
    congr 1
    cases side <;> simp only [ext,Bool.false_eq_true,ite_false,ite_true,cut,shift,outR,outL,sample]
    all_goals congr 2
    all_goals push_cast
    all_goals ring

/-- Every dynamically generated mask correction reduces to genuine
    diagonal samples and the two endpoints on a single original row. -/
theorem physical_flux (side : Bool) (r A t : Nat) :
    let T := A+2^r*t
    let b := cut side (2^r*t)
    flux (ext side) r (actual A) t =
      xor (samples side r T b)
        (xor (cell T (shift side b 1)) (cell T (shift side b (2^r)))) := by
  exact (join side r A t).trans (telescope_flux side r _ _)

/-- Original singleton core response at a dyadic multiple, measured at the
    original center. Both corrections are kept at the same starting packet. -/
theorem actual_core (r d A : Nat) :
    response (Interior.core A) (2^r*d) A 0 =
    xor (response (mask (compress r (actual A))) d 0 0)
      (response (edge (flux outR r (actual A)) (flux outL r (actual A))) d 0 0) := by
  have h := NestTransfer.tower r (mask (actual A)) d 0 0
  rw [Nat.mul_zero,mul_zero,MaskTower.tower] at h
  unfold plus at h
  rw [Region.linear] at h
  have eq : mask (actual A) = fun n=>Interior.core A (A+n) := funext (fun t => funext (origin A t))
  rw [eq,later,Nat.add_zero] at h
  exact h

end Rule30Submission.MaskJoined
