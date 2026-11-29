import AlternatingRanks
import Ruliology.CellularAutomata.Rule30StripCertificates

namespace Rule30Submission.AlternatingLock
open Ruliology.CellularAutomata.Rule30StripCertificates

/-- Four pair codes are different at all six comparisons. -/
def Square (a b c d : Nat) : Prop := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d
instance (a b c d : Nat) : Decidable (Square a b c d) := by unfold Square;infer_instance

private def read (row older oldest : Nat) :=
  ((ranks.getD (4*oldest+older) 0) >>> (16*row))%65536
private def next (code : Nat) := ([0,1,3,2,5,6,4,8,9,10,7,11,12,13,14,15] : List Nat).getD code code
private def positive (code : Nat) := code=1 ∨ code=2 ∨ code=4 ∨ code=7
private instance (code : Nat) : Decidable (positive code) := by unfold positive;infer_instance
private def walk : Nat→Nat→Nat
  | 0,c => c
  | t+1,c => next (walk t c)

private theorem twelve : ∀ c : Fin 16,walk 12 c.val=c.val := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ a : Fin 64, ∀ b c : Fin 4,
    let val:=read a.val b.val c.val
    (positive (val%16) ↔ a.val%4=0) ∧
    ∀ r s : Bool,let n:=stripStep 6 false s (stripStep 6 true r a.val)
      let newVal:=read n (a.val%4) b.val
      ¬Square c.val b.val (a.val%4) (n%4) →
      newVal/16≤val/16 ∧ (newVal/16=val/16 → newVal%16=next (val%16)) := by
  decide +kernel

/-- Every infinite sampled strip path that avoids a full square on four
consecutive visits has a 12-periodic tail in the indicator of eastern 00.
The two history words at the first tested transition come from the first two
actual visits. Every pair of history words was admitted by the certificate. -/
theorem locked (row : Nat→Fin 64)
    (legal : ∀ k,∃ r s : Bool,(row (k+1)).val=stripStep 6 false s (stripStep 6 true r (row k).val))
    (avoid : ∀ k,¬Square ((row k).val%4) ((row (k+1)).val%4) ((row (k+2)).val%4) ((row (k+3)).val%4)) :
    ∃T,∀k,T≤k → ((row (k+12)).val%4=0 ↔ (row k).val%4=0) := by
  let code (k : Nat) := read (row (k+2)).val ((row (k+1)).val%4) ((row k).val%4)
  have emit (k : Nat) : positive (code k%16) ↔ (row (k+2)).val%4=0 :=
    (checked (row (k+2)) ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩).1
  have transition (k : Nat) :
      code (k+1)/16≤code k/16 ∧ (code (k+1)/16=code k/16 → code (k+1)%16=next (code k%16)) := by
    obtain ⟨r,s,move⟩:=legal (k+2)
    have tab:=(checked (row (k+2)) ⟨(row (k+1)).val%4,Nat.mod_lt _ (by decide)⟩
      ⟨(row k).val%4,Nat.mod_lt _ (by decide)⟩).2 r s
    dsimp only at tab
    rw [←move] at tab
    exact tab (avoid k)
  obtain ⟨B,_,fixed⟩:=antitone_eventually_const (fun k=>code k/16) 0 (fun t _=>(transition t).1)
  have iter (k : Nat) (hk : B≤k) (n : Nat) : code (k+n)%16=walk n (code k%16) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change code (k+n+1)%16=next (walk n (code k%16))
      rw [←ih]
      exact (transition _).2 ((fixed _ (by omega)).trans (fixed _ (by omega)).symm)
  refine ⟨B+2,fun k hk=>?_⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 2≤k by omega)
  have out:=iter j (by omega) 12
  rw [twelve ⟨_,Nat.mod_lt _ (by decide)⟩] at out
  change code (j+12)%16=code j%16 at out
  have result:=emit (j+12)
  rw [out] at result
  replace result:=result.symm.trans (emit j)
  simpa only [show j+12+2=2+j+12 by omega,show j+2=2+j by omega] using result

end Rule30Submission.AlternatingLock
