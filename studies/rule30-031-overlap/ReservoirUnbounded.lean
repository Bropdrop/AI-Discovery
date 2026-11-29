import ReservoirWord
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.ReservoirUnbounded
open Rule30Submission.ReservoirWord
open Ruliology.CellularAutomata Rule30Jen

/-- Two bounded-period completions of a common central word coincide even
    on both margins, by applying finite-word uniqueness in each direction. -/
private theorem margins (f g : Nat → Bool) (b P p q : Nat) (hp : 0<p) (hq : 0<q)
    (bp : p≤b) (bq : q≤b) (fp : Fits f (2*b+2*P) p) (gq : Fits g (2*b+2*P) q)
    (middle : ∀ i,i<2*b → f (P+i)=g (P+i)) : ∀ i,i<2*b+2*P → f i=g i := by
  have forward {v : Nat→Bool} {j : Nat} (fits : Fits v (2*b+2*P) j) :
      Fits (fun i => v (P+i)) (2*b+P) j := by
    intro i hi
    exact (show v (P+(i+j))=v (P+i) by rw [←Nat.add_assoc]; exact fits _ (by omega))
  have backward {v : Nat→Bool} {j : Nat} (fits : Fits v (2*b+2*P) j) :
      Fits (fun i => v (P+2*b-1-i)) (P+2*b) j := by
    intro i hi
    have eqv : P+2*b-1-(i+j)+j=P+2*b-1-i := by omega
    change v (P+2*b-1-(i+j))=v (P+2*b-1-i)
    rw [←eqv]
    exact (fits _ (by omega)).symm
  have east := unique _ _ (2*b+P) p q hp hq (forward fp) (forward gq)
    (fun i hi => middle i (by omega))
  have west := unique _ _ (P+2*b) p q hp hq (backward fp) (backward gq)
    (fun i hi => by
      rw [show P+2*b-1-i=P+(2*b-1-i) by omega]
      exact middle (2*b-1-i) (by omega))
  intro i hi
  by_cases side : P ≤ i
  · simpa only [show P+(i-P)=i by omega] using east (i-P) (by omega)
  · simpa only [show P+2*b-1-(P+2*b-1-i)=i by omega] using west (P+2*b-1-i) (by omega)

def line (x : Int) (t i : Nat) := cell t (x+(i:Int))

private theorem cone (x : Int) (A B W : Nat) (same : ∀ i,i<W → line x A i=line x B i)
    (s j : Nat) (west : s≤j) (east : j+s<W) : line x (A+s) j=line x (B+s) j := by
  induction s generalizing j with
  | zero => exact same _ (by omega)
  | succ s ih =>
    have ew := ih (j-1) (by omega) (by omega)
    have ec := ih j (by omega) (by omega)
    have ee := ih (j+1) (by omega) (by omega)
    simp only [line] at ew ec ee ⊢
    change rule _ _ _=rule _ _ _
    simp only [show x+(j:Int)-1=x+((j-1:Nat):Int) by omega,
      show x+(j:Int)+1=x+((j+1:Nat):Int) by omega]
    congr 1

/-- On every arithmetic progression there is a sampled row whose specified
    spatial window has no positive period through b. The start and spatial
    position are arbitrary; no center-periodicity hypothesis is involved. -/
theorem unbounded (x : Int) (N P b : Nat) (pos : 0<P) (large : 0<b) :
    ∃ v : Nat, ∀ p,0<p → p≤b → ¬Fits (line x (N+v*P)) (2*b+2*P) p := by
  by_contra! bounded
  let W:=2*b+2*P
  let state (t : Nat) (i : Fin (2*b)) := line x t (P+i.val)
  obtain ⟨u,v,ne,eqv⟩ := Finite.exists_ne_map_eq_of_infinite (fun j : Nat => state (N+j*P))
  obtain ⟨i,j,ij,eqv⟩ : ∃ i j : Nat,i<j ∧ state (N+i*P)=state (N+j*P) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨u,v,lt,eqv⟩
    · exact ⟨v,u,gt,eqv.symm⟩
  let A:=N+i*P
  let B:=N+j*P
  have ltAB : A<B := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ij pos) _
  have expand (k : Nat) (hit : state (A+k*P)=state (B+k*P)) :
      ∀ z,z<W → line x (A+k*P) z=line x (B+k*P) z := by
    obtain ⟨p,pp,pb,fp⟩:=bounded (i+k)
    obtain ⟨q,pq,qb,fq⟩:=bounded (j+k)
    have a : N+(i+k)*P=A+k*P := by dsimp [A]; rw [Nat.add_mul,Nat.add_assoc]
    have e : N+(j+k)*P=B+k*P := by dsimp [B]; rw [Nat.add_mul,Nat.add_assoc]
    rw [a] at fp
    rw [e] at fq
    exact margins _ _ b P p q pp pq pb qb fp fq (fun z hz => congrFun hit ⟨z,hz⟩)
  have hit (k : Nat) : state (A+k*P)=state (B+k*P) := by
    induction k with
    | zero => simpa only [Nat.zero_mul,Nat.add_zero] using eqv
    | succ k ih =>
      funext z
      dsimp only [state]
      rw [Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc]
      exact cone x _ _ W (expand k ih) P (P+z.val) (by omega) (by dsimp [W]; omega)
  have repeated (z : Nat) (w : P≤z) (e : z+P≤W) :
      EventuallyPeriodic (fun t => line x t z) := by
    refine ⟨A,B-A,by omega,?_⟩
    intro t room
    let k:=(t-A)/P
    let s:=(t-A)%P
    have modlt : s<P := Nat.mod_lt _ pos
    have d : k*P+s=t-A := by
      have h := Nat.mod_add_div (t-A) P
      change (t-A)/P*P+(t-A)%P=t-A
      rw [Nat.mul_comm,Nat.add_comm]; exact h
    have local_ := cone x _ _ W (expand k (hit k)) s z (by omega) (by omega)
    simpa only [show A+k*P+s=t by omega,show B+k*P+s=t+(B-A) by omega] using local_.symm
  apply jen (x+P) (x+(P+1:Nat)) (by omega)
  exact ⟨repeated P (by omega) (by dsimp [W]; omega),
    repeated (P+1) (by omega) (by dsimp [W]; omega)⟩

end Rule30Submission.ReservoirUnbounded
