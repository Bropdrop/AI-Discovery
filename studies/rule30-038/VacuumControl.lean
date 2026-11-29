import PulseMass
import Rule30Equivalents.Genericity

namespace Rule30Submission.VacuumControl
open Ruliology.CellularAutomata Rule30Realization
open Rule30Submission.VacuumTree Rule30Submission.WordSuffix Function

/-- Chronological reading of the last k cells of a reverse-indexed history.
Index zero of the history itself denotes the all-white endpoint. -/
def word (past : Nat → Row) (k : Nat) (i : Fin k) : Bool :=
  past (k-i.val) 0

/-- One common infinite genuine ancestry passes the whole family of suffix
tests. Every nonempty chronological word ends black, and every shorter word
is its literal suffix. -/
theorem coherent :
    ∃ past : Nat → Row, past 0=white ∧ past 1=black ∧
      (∀ n,F (past (n+1))=past n) ∧
      (∀ m k (cut : k≤m),last cut (word past m)=word past k) ∧
      (∀ k,PulseMass.VacuumWord (word past k)) ∧
      (∀ k,word past (k+1) ⟨k,by omega⟩=true) := by
  classical
  have onto : Function.Surjective F := Rule30Equivalents.Genericity.surjective_evol_one
  let pick (x : Row) := Classical.choose (onto x)
  have prev (x : Row) : F (pick x)=x := Classical.choose_spec (onto x)
  let past : Nat → Row := fun n => match n with
    | 0 => white
    | k+1 => pick^[k] black
  have step (n : Nat) : F (past (n+1))=past n := by
    cases n with
    | zero => rfl
    | succ n => simpa only [past,iterate_succ_apply'] using prev (pick^[n] black)
  have interval (j i : Nat) : (F^[j]) (past (j+i))=past i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply,show j+1+i=(j+i)+1 by omega,step,ih]
  refine ⟨past,rfl,rfl,step,?_,?_,?_⟩
  · intro m k cut
    funext i
    change past (m-(m-k+i.val)) 0=past (k-i.val) 0
    rw [show m-(m-k+i.val)=k-i.val by omega]
  · intro k
    refine ⟨past k,by simpa only [Nat.add_zero] using interval k 0,fun i=>?_⟩
    have eq := interval i.val (k-i.val)
    rw [show i.val+(k-i.val)=k by omega,iterF] at eq
    exact congrFun eq 0
  · intro k
    change past (k+1-k) 0=true
    rw [show k+1-k=1 by omega]
    rfl

end Rule30Submission.VacuumControl
