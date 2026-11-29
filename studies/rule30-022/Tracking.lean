import R019

namespace Rule30Submission.Tracking
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Blocks Rule30Submission.Filter

private theorem front (z : Field) (n : Nat) : run (L z) n=run z (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg L ih

private theorem even_read (n : Nat) : g (2*n)=false := by
  have eqn := congrFun (decimation (point 1) 1 n) 0
  have z : sample 2 (point 1)=(fun _ => false) := by
    funext x; simp [sample,point]; omega
  have zero (m : Nat) : run (fun _ => false) m=(fun _ => false) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [run,ih]; rfl
  change run (sample 2 (point 1)) n 0 = run (point 1) (n*2) 0 at eqn
  rw [z,zero] at eqn
  simpa [g,readout,Nat.mul_comm] using eqn.symm

private theorem odd_read (n : Nat) : g (2*n+1) = !(g n) := by
  let y := sample 2 (L (point 1))
  have outer : Outer y 1 := by
    constructor
    · decide +kernel
    · intro j hj
      have h : (1:Int)<(j:Int) := by exact_mod_cast hj
      simp [y,shell,sample,L,three,point,show j≠0 by omega,show 2*(j:Int)≠1 by omega,
        show -(2*(j:Int))+1≠ -1 by omega,show 2*(j:Int)≠ -1 by omega,show 2*(j:Int)+1≠ -1 by omega]
  have eqn := congrFun (decimation (L (point 1)) 1 n) 0
  have relate : readout y n=g (2*n+1) := by
    simpa [y,readout,sample,g,front,Nat.mul_comm] using eqn
  rw [←relate,one_shell y outer]
  change xor true (g n)= !(g n)
  cases g n <;> rfl

-- n corresponds to m-1, so these are the samples 2m-2 and 4m-2.
theorem signature_flip (n : Nat) : lag 1 g (4*n+2) = !(lag 1 g (2*n)) := by
  simp only [lag,show 4*n+2=2*(2*n+1) by omega,even_read,odd_read]
  cases g n <;> rfl

theorem forced_flip (b k P T n : Nat) (hp : 0<P) (fits : 2*b+1+P≤2^k)
    (per : ∀ t≥T,center (t+P)=center t) (late : T≤(2*n+1)*2^k+1-P) :
    extract (2^k) P (future (2*b+2)) (4*n+2) =
      !(extract (2^k) P (future (2*b+2)) (2*n)) := by
  have le := Nat.mul_le_mul_right (2^k) (show 2*n+1≤4*n+2+1 by omega)
  rw [required_tail b k P T _ hp fits per (by omega),required_tail b k P T _ hp fits per late]
  exact signature_flip n

end Rule30Submission.Tracking
