import ReservoirCount
import ReservoirBranch

namespace Rule30Submission.ReservoirPhase
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.ReservoirCount

/-- Complete actual eastern snapshots sampled at a single temporal phase;
    eastern site one is encoded at word index zero. -/
def rows (N P t i : Nat) := cell (N+t*P) ((i+1:Nat):Int)

theorem split (N P : Nat) (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (k : Nat) (hk : 0<k) : Branched (rows N P) k P := by
  intro m
  obtain ⟨i,j,_,_,same,diff⟩:=ReservoirBranch.branch k (N+m*P) P hk pos
    (fun t h=>per t (by omega))
  refine ⟨m+i,by omega,m+j,by omega,?_,?_⟩
  · change ReservoirBranch.prefix k (N+(m+i)*P)=ReservoirBranch.prefix k (N+(m+j)*P)
    simpa only [Nat.add_mul,Nat.add_assoc] using same
  · change ReservoirBranch.prefix (k+P) (N+(m+i)*P)≠ReservoirBranch.prefix (k+P) (N+(m+j)*P)
    simpa only [Nat.add_mul,Nat.add_assoc] using diff

/-- At every width and at every late phase, a fixed pair of distinct
    eastern extensions shares its entire k-bit prefix; each word recurs
    at unboundedly many ages of that very phase. -/
theorem cofinal (N P k : Nat) (hk : 0<k) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) :
    ∃ w z : Word (k+P),w≠z ∧
      (∀ i : Fin k,w ⟨i.val,by omega⟩=z ⟨i.val,by omega⟩) ∧
      recurs (rows N P) (k+P) w ∧ recurs (rows N P) (k+P) z :=
  cofinal_branch _ _ _ (split N P pos per k hk)

theorem recurrent_count (N P : Nat) (pos : 0<P) (per : ∀t≥N,cell (t+P) 0=cell t 0)
    (n : Nat) : n+1 ≤ (reservoir (rows N P) (1+n*P)).card :=
  growth _ _ _ (split N P pos per)

end Rule30Submission.ReservoirPhase
