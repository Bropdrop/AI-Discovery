import ResetTail

namespace Rule30Submission.PhaseExclusion
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.ResetTail

/-- Decode leftward from an old pair using the indicated new-row prefix.
    Index zero of the prefix is the new first neighbor. -/
def readback (w : Nat→Bool) : Nat→Bool→Bool→Bool
  | 0,a,_ => a
  | n+1,a,b => readback w n (xor (w n) (a || b)) a

private theorem reads (f : Int→Bool) (i : Int) (w : Nat→Bool) (d : Nat)
    (bits : ∀ j<d, w j=step f (i+j+1)) :
    readback w d (f (i+d)) (f (i+d+1))=f i := by
  induction d with
  | zero => simp [readback]
  | succ d ih =>
    rw [readback,bits d (by omega)]
    have inv:=rule_left (f (i+d)) (f (i+d+1)) (f (i+d+1+1))
    rw [show i+((d+1:Nat):Int)=i+d+1 by omega,step,show i+(d:Int)+1-1=i+d by omega,←inv]
    exact ih (fun j hj=>bits j (by omega))

private theorem phase (f : Nat→Bool) (N P : Nat)
    (period : ∀ t≥N,f (t+P)=f t) (n : Nat) : f (N+n*P)=f N := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,period _ (by omega),ih]

/-- A reset at any offset in an actual finite eastern prefix determines
    the preceding center bit. The synthetic last bit does not enter the
    readout because its left neighbor is known to be black. -/
theorem recover (x : Int→Bool) (t : Nat) (i : Int) (w : Nat→Bool) (d k : Nat)
    (bits : ∀ j<d,w j=evol x (t+1) (i+j+1))
    (reset : Reset (evol x (t+1)) (i+d+1) (3*k+1)) :
    readback w d true false=evol x t i := by
  have b:=black (evol x t) (i+d+1) k reset
  rw [show i+(d:Int)+1-1=i+d by omega] at b
  have h:=reads (evol x t) i w d bits
  rw [b] at h
  cases d with
  | zero => exact h
  | succ n => simpa only [readback,Bool.true_or] using h

/-- The exact diagnostic available from an observed finite word. A word
    which fails this equality at a proposed phase cannot occur in that
    phase, regardless of any continuation of the word to its east. -/
theorem phase_readback (x : Int→Bool) (N P n : Nat) (i : Int) (w : Nat→Bool)
    (d k K : Nat) (period : ∀ t≥N,evol x (t+P) i=evol x t i)
    (width : d+(3*k+1)+1<K)
    (seen : ∀ j<K,evol x (N+1+n*P) (i+j+1)=w j)
    (left : w d=false) (right : w (d+(3*k+1)+1)=false)
    (run : ∀ j<3*k+1,w (d+j+1)=true) :
    readback w d true false=evol x N i := by
  let t:=N+n*P
  have at_ (j : Nat) (small : j<K) : evol x (t+1) (i+j+1)=w j := by
    simpa only [show t+1=N+1+n*P by dsimp [t]; omega] using seen j small
  have r : Reset (evol x (t+1)) (i+d+1) (3*k+1) := by
    refine ⟨(at_ d (by omega)).trans left,?_,?_⟩
    · rw [show i+(d:Int)+1+((3*k+1:Nat):Int)+1=i+((d+(3*k+1)+1:Nat):Int)+1 by omega]
      exact (at_ _ (by omega)).trans right
    · intro j hj
      rw [show i+(d:Int)+1+j+1=i+((d+j+1:Nat):Int)+1 by omega]
      exact (at_ _ (by omega)).trans (run j hj)
  exact (recover x t i w d k (fun j hj=>(at_ j (by omega)).symm) r).trans
    (phase (fun a=>evol x a i) N P period n)

/-- At every tick immediately after the given white phase, the eastern
    word cannot start with a zero, 3k+1 ones, and a zero. -/
theorem white_phase (x : Int→Bool) (N P n : Nat) (i : Int)
    (period : ∀ t≥N,evol x (t+P) i=evol x t i) (white : evol x N i=false)
    (k : Nat) : ¬ Reset (evol x (N+1+n*P)) (i+1) (3*k+1) := by
  intro reset
  rw [show N+1+n*P=(N+n*P)+1 by omega] at reset
  have b:=black (evol x (N+n*P)) (i+1) k reset
  rw [show i+1-1=i by omega,phase (fun a=>evol x a i) N P period n,white] at b
  contradiction

end Rule30Submission.PhaseExclusion
