import AlternatingLock
import Mathlib.Tactic

namespace Rule30Submission.AlternatingSquare
open Ruliology.CellularAutomata Rule30Jen Rule30StripCertificates Rule30MaskedJen

/-- The first eastern cell is the low bit, the second eastern cell the high bit. -/
def eastWord (t : Nat) := (cell t 1).toNat+2*(cell t 2).toNat

private def row (T k : Nat) : Fin 64 := ⟨encRow (T+2*k) 0 6,(enc_encRow 6 _ _).1⟩

private theorem word (T k : Nat) : (row T k).val%4=eastWord (T+2*k) := by
  have table : ∀i:Fin 64,i.val%4=(i.val.testBit 0).toNat+2*(i.val.testBit 1).toNat := by
    decide +kernel
  rw [table]
  unfold row eastWord
  rw [(enc_encRow 6 (T+2*k) 0).2 0 (by decide),(enc_encRow 6 (T+2*k) 0).2 1 (by decide)]
  rfl

private theorem advance (t : Nat) : encRow (t+1) 0 6 =
    stripStep 6 (cell t 0) (cell t 7) (encRow t 0 6) := by
  have l:=enc_encRow 6 (t+1) 0
  have r:=enc_step (enc_encRow 6 t 0)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<6
  · exact (l.2 i h).trans (r.2 i h).symm
  · have le : 2^(6:Nat)≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (l.1.trans_le le)).trans
      (Nat.testBit_lt_two_pow (r.1.trans_le le)).symm

private theorem legal (T : Nat)
    (clock : ∀k,cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false) (k : Nat) :
    ∃r s:Bool,(row T (k+1)).val=stripStep 6 false s (stripStep 6 true r (row T k).val) := by
  refine ⟨cell (T+2*k) 7,cell (T+2*k+1) 7,?_⟩
  change encRow (T+2*(k+1)) 0 6=_
  rw [show T+2*(k+1)=(T+2*k+1)+1 by omega,advance,advance,(clock k).1,(clock k).2]
  rfl

private theorem white_after_black (t : Nat) (black : cell t 0=true) :
    cell (t+1) 1=decide (eastWord t=0) := by
  change rule (cell t 0) (cell t 1) (cell t 2)=_
  rw [black]
  unfold eastWord
  cases cell t 1 <;> cases cell t 2 <;> rfl

private theorem impossible (T n : Nat)
    (clock : ∀k,cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (fixed : ∀k,n≤k → (eastWord (T+2*(k+12))=0 ↔ eastWord (T+2*k)=0)) : False := by
  apply masked_jen 0 (T:=T+2*n) (P:=24) (by decide)
  · intro t ht
    let k := (t-T)/2
    by_cases h : t=T+2*k
    · rw [h,show T+2*k+24=T+2*(k+12) by omega,(clock k).1,(clock (k+12)).1]
    · have h' : t=T+2*k+1 := by dsimp [k] at *;omega
      rw [h',show T+2*k+1+24=T+2*(k+12)+1 by omega,(clock k).2,(clock (k+12)).2]
  · intro t ht hw
    let k := (t-T)/2
    have h : t=T+2*k+1 := by
      by_contra off
      have even : t=T+2*k := by dsimp [k] at *;omega
      rw [even,(clock k).1] at hw
      contradiction
    change cell (t+24) 1=cell t 1
    rw [h,show T+2*k+1+24=T+2*(k+12)+1 by omega,
      white_after_black _ (clock (k+12)).1,white_after_black _ (clock k).1]
    simp only [fixed k (by omega : n≤k)]

open Rule30Submission.AlternatingLock

/-- If the true singleton center were eventually alternating, arbitrarily
late groups of four successive black ticks would exhibit all four eastern
two-cell words. The four observations are on one physical orbit. -/
theorem arbitrarily_late (T N : Nat)
    (clock : ∀k,cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false) :
    ∃k,N≤k ∧ Square (eastWord (T+2*k)) (eastWord (T+2*(k+1)))
      (eastWord (T+2*(k+2))) (eastWord (T+2*(k+3))) := by
  let B:=T+2*N
  have rebase (k : Nat) : B+2*k=T+2*(N+k) := by dsimp [B];omega
  have bc (k : Nat) : cell (B+2*k) 0=true ∧ cell (B+2*k+1) 0=false := by
    rw [rebase]; exact clock _
  by_contra none
  have avoid (k : Nat) : ¬Square ((row B k).val%4) ((row B (k+1)).val%4)
      ((row B (k+2)).val%4) ((row B (k+3)).val%4) := by
    intro event
    apply none
    refine ⟨N+k,by omega,?_⟩
    simpa only [word,rebase,Nat.add_assoc] using event
  obtain ⟨n,repeats⟩:=locked (row B) (legal B bc) avoid
  apply impossible B n bc
  intro k hk
  simpa only [word] using repeats k hk

end Rule30Submission.AlternatingSquare
