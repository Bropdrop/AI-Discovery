import ReservoirBranch
import ReservoirWord

namespace Rule30Submission.ReservoirPeriod
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission ReservoirWord ReservoirBranch

def east (t i : Nat) := cell t ((i+1:Nat):Int)

/-- From any selected center phase after onset, a nearby eastern row segment
    breaks *every* candidate spatial period up to b, at a certified finite age.
    The spatial bound and the temporal lag are independent. -/
theorem breaks (b P N : Nat) (positive : 0<b) (pos : 0<P)
    (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ j : Nat, N+j*P≤2*(N+2^(2*b)*P) ∧
      ∀ p,0<p → p≤b → ¬ Fits (east (N+j*P)) (2*b+P) p := by
  obtain ⟨i,j,lt,cap,short,long⟩:=branch (2*b) N P (by omega) pos per
  by_contra! missed
  have low : N+i*P≤N+j*P := Nat.add_le_add_left (Nat.mul_le_mul_right P (Nat.le_of_lt lt)) _
  obtain ⟨p,hp,smallp,fp⟩:=missed i (low.trans cap)
  obtain ⟨q,hq,smallq,gq⟩:=missed j cap
  apply long
  funext a
  exact unique _ _ _ _ _ hp hq fp gq (fun k hk=>
    congrFun short (⟨k,by omega⟩ : Fin (2*b))) a.val a.isLt

end Rule30Submission.ReservoirPeriod
