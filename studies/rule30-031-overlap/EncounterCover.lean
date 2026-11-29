import ReservoirPhase

namespace Rule30Submission.EncounterCover
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.ReservoirCount
open Rule30Submission.ReservoirPhase

/-- A forcing word recurs at the chosen phase if the admissible surviving
    *recurrent* words of this width fit in a list of at most n exceptions.
    The possible exceptions can already incorporate genuine source constraints. -/
theorem sparse_survivors (N P n : Nat) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) (forces : Word (1+n*P)→Prop)
    (survive : Finset (Word (1+n*P))) (few : survive.card≤n)
    (cover : ∀ w, recurs (rows N P) (1+n*P) w → ¬forces w → w∈survive) :
    ∃ w,forces w ∧ recurs (rows N P) (1+n*P) w := by
  classical
  by_contra! miss
  have incl : reservoir (rows N P) (1+n*P) ⊆ survive := by
    intro w hw
    have hit : recurs (rows N P) (1+n*P) w := by simpa [reservoir] using hw
    exact cover w hit (fun forced=>miss w forced hit)
  have lower:=recurrent_count N P pos per n
  have upper:=(Finset.card_le_card incl).trans few
  omega

/-- In particular, if the entire complement of a forcing family has at
    most n elements, one fixed member recurs arbitrarily late on this phase. -/
theorem count (N P n : Nat) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) (forcing : Finset (Word (1+n*P)))
    (few : (Finset.univ \ forcing).card≤n) :
    ∃ w∈forcing,∀ m,∃ q≥m,ReservoirBranch.prefix (1+n*P) (N+q*P)=w := by
  classical
  apply sparse_survivors N P n pos per (fun w=>w∈forcing) (Finset.univ \ forcing) few
  intro w _ outside
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside⟩

/-- Forcing by prefix separation, at any prescribed late sample index m.
    If two possible nonforcing words at width k+P cannot share their first
    k bits, the singleton meets the family before the displayed deadline. -/
theorem deadline (N P k m : Nat) (hk : 0<k) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) (forces : Word (k+P)→Prop)
    (unique : ∀ v w,¬forces v → ¬forces w →
      shorten (by omega : k≤k+P) v=shorten (by omega : k≤k+P) w → v=w) :
    ∃ q≥m, N+q*P≤2*(N+m*P+2^k*P) ∧ forces (ReservoirBranch.prefix (k+P) (N+q*P)) := by
  let A:=N+m*P
  obtain ⟨i,j,lt,cap,same,diff⟩:=ReservoirBranch.branch k A P hk pos
    (fun t ht=>per t (by dsimp [A] at ht; omega))
  have same_ : shorten (by omega : k≤k+P) (ReservoirBranch.prefix (k+P) (A+i*P)) =
      shorten (by omega : k≤k+P) (ReservoirBranch.prefix (k+P) (A+j*P)) := same
  have force : forces (ReservoirBranch.prefix (k+P) (A+i*P)) ∨
      forces (ReservoirBranch.prefix (k+P) (A+j*P)) := by
    by_contra! no
    exact diff (unique _ _ no.1 no.2 same_)
  have idx (h : Nat) : N+(m+h)*P=A+h*P := by simp only [A,Nat.add_mul,Nat.add_assoc]
  rcases force with fi|fj
  · refine ⟨m+i,by omega,?_,?_⟩
    · rw [idx]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right P lt.le) A).trans cap
    · rwa [idx]
  · exact ⟨m+j,by omega,by rwa [idx],by rwa [idx]⟩

/-- Covering by cylinders of mixed depths. A certificate at the common
    width k+P delivers an actual firing word at its own certified depth. -/
def covered (family : ∀ l,Word l→Prop) {h : Nat} (w : Word h) : Prop :=
  ∃ l,∃ le_ : l≤h, family l (shorten le_ w)

theorem mixed_deadline (N P k m : Nat) (hk : 0<k) (pos : 0<P)
    (per : ∀t≥N,cell (t+P) 0=cell t 0) (family : ∀ l,Word l→Prop)
    (unique : ∀ v w : Word (k+P),¬covered family v → ¬covered family w →
      shorten (by omega : k≤k+P) v=shorten (by omega : k≤k+P) w → v=w) :
    ∃ q≥m,N+q*P≤2*(N+m*P+2^k*P) ∧
      ∃ l≤k+P,family l (ReservoirBranch.prefix l (N+q*P)) := by
  obtain ⟨q,late,cap,l,le_,hit⟩:=deadline N P k m hk pos per (covered family) unique
  exact ⟨q,late,cap,l,le_,hit⟩

end Rule30Submission.EncounterCover
