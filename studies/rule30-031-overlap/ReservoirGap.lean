import ReservoirClock

namespace Rule30Submission.ReservoirGap
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.CounterLift

/-- An isolated western edge of a finite causal cone propagates at unit speed.
    Cells farther to its east or west do not enter this observation. -/
private theorem local_edge (w : Int→Bool) (j : Int) (P : Nat) (on : w j=true)
    (white : ∀ x, j-2*(P:Int)≤x → x<j → w x=false) :
    evol w P (j-(P:Int))=true := by
  let e : Int→Bool := fun x=>decide (x=j)
  have h := light w e P (j-P) (by
    intro z lo hi
    by_cases same : z=j
    · simpa only [e,same,decide_true] using on
    · have smaller : z<j := by omega
      rw [white z (by omega) smaller]; exact (decide_eq_false same).symm)
  exact h.trans (Rule30FiniteConfigs.evol_left_edge (x:=e) (lo:=j)
    (by simp [e]) (fun x l=>decide_eq_false (by omega)) P)

/-- Even finite agreement of the center and its OR mask at two times P apart
    forces a black within the next 2P western sites from each black anchor whose
    depth d satisfies d+P≤H. No right-hand initial condition is needed. -/
theorem window_gap (v : Int→Bool) (t P H d : Nat) (i : Int) (positive : 0<P)
    (center : ∀ s≤H,evol v (t+s) i=evol v (t+P+s) i)
    (gate : ∀ s<H,orCol v i (t+s)=orCol v i (t+P+s))
    (enough : d+P≤H) (on : evol v t (i-(d:Int))=true) :
    ∃ e : Nat,d<e ∧ e≤d+2*P ∧ evol v t (i-(e:Int))=true := by
  by_contra! none
  let j:=i-(d:Int)
  have white (x : Int) (lo : j-2*(P:Int)≤x) (hi : x<j) : evol v t x=false := by
    let e:=(i-x).toNat
    have eq : i-(e:Int)=x := by dsimp [e,j] at *; omega
    have h:=none e (by dsimp [e,j] at *; omega) (by dsimp [e,j] at *; omega)
    rw [eq] at h
    cases h' : evol v t x <;> simp [h'] at *
  have hit:=local_edge (evol v t) j P on white
  rw [←shift] at hit
  have agree := (determine v H center gate (d+P) 0 (by omega)).1
  rw [Nat.add_zero,Nat.add_zero,show i-((d+P:Nat):Int)=j-P by dsimp [j]; omega,hit] at agree
  have off:=white (j-P) (by omega) (by omega)
  rw [off] at agree
  contradiction

private def advance (next : Nat→Nat) (d : Nat) : Nat→Nat
  | 0 => d
  | n+1 => next (advance next d n)

/-- Quantitative finite-prefix cost. An agreement window with H+P at least
    d+2PK (the center includes its last reading) forces K+1 distinct western
    black cells beginning at an anchor of depth d, with no gap exceeding 2P. -/
theorem window_budget (v : Int→Bool) (t P H d K : Nat) (i : Int) (positive : 0<P)
    (center : ∀ s≤H,evol v (t+s) i=evol v (t+P+s) i)
    (gate : ∀ s<H,orCol v i (t+s)=orCol v i (t+P+s))
    (enough : d+2*P*K≤H+P) (on : evol v t (i-(d:Int))=true) :
    ∃ f : Fin (K+1) ↪ Nat, f 0=d ∧
      (∀ b : Fin (K+1),d+b.val≤f b ∧ f b≤d+2*P*b.val ∧ evol v t (i-((f b):Int))=true) ∧
      ∀ b : Fin K,f b.succ≤f b.castSucc+2*P := by
  classical
  let ok (x y : Nat) := x<y ∧ y≤x+2*P ∧ evol v t (i-(y:Int))=true
  let next (x : Nat) := if h : ∃y,ok x y then Classical.choose h else x+1
  have larger (x : Nat) : x<next x := by
    dsimp only [next]
    split
    next h => exact (Classical.choose_spec h).1
    next => omega
  let path:=advance next d
  have strict : StrictMono path := strictMono_nat_of_lt_succ (fun n=>larger (path n))
  have select (n : Nat) (hn : n<K) (bound : path n≤d+2*P*n)
      (black : evol v t (i-((path n):Int))=true) : ok (path n) (path (n+1)) := by
    have le : 2*P*(n+1)≤2*P*K := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at le
    have ex : ∃y,ok (path n) y := window_gap _ _ _ _ _ _ positive center gate (by omega) black
    change ok (path n) (next (path n))
    simp only [next,dite_eq_left ex]
    exact Classical.choose_spec ex
  have good (n : Nat) (nK : n≤K) :
      d+n≤path n ∧ path n≤d+2*P*n ∧ evol v t (i-((path n):Int))=true := by
    induction n with
    | zero => exact ⟨by simp [path,advance],by simp [path,advance],on⟩
    | succ n ih =>
      obtain ⟨l,r,b⟩:=ih (by omega)
      obtain ⟨inc,cap,black⟩:=select n (by omega) r b
      rw [Nat.mul_succ]
      exact ⟨by omega,by omega,black⟩
  let f : Fin (K+1) ↪ Nat := ⟨fun b=>path b.val,fun _ _ eq=>Fin.ext (strict.injective eq)⟩
  refine ⟨f,rfl,fun b=>good b.val (by omega),?_⟩
  intro b
  have h:=good b.val (by omega)
  exact (select b.val b.isLt h.2.1 h.2.2).2.1

/-- At a fixed phase of the two joint clocks, every black in the western
    half has another black at distance at most 2P farther west. -/
theorem clock_gap (v : Int→Bool) (T P : Nat) (i : Int) (positive : 0<P)
    (center : ∀ t≥T,evol v (t+P) i=evol v t i)
    (gate : ∀ t≥T,orCol v i (t+P)=orCol v i t)
    (s d : Nat) (on : evol v (T+s) (i-(d:Int))=true) :
    ∃ e : Nat,d<e ∧ e≤d+2*P ∧ evol v (T+s) (i-(e:Int))=true := by
  apply window_gap v (T+s) P (d+P) d i positive _ _ (by omega) on
  · intro r _
    rw [show T+s+P+r=T+s+r+P by omega,center _ (by omega)]
  · intro r _
    rw [show T+s+P+r=T+s+r+P by omega,gate _ (by omega)]

/-- The factor two is already necessary at P=1: the fixed checkerboard has a
    black at zero and a white immediately to its west. -/
theorem sharp_at_one : ∃ v : Int→Bool, (∀ t x,evol v t x=v x) ∧
    v 0=true ∧ v (-1)=false ∧ v (-2)=true := by
  let v : Int→Bool := fun x=>decide (x%2=0)
  refine ⟨v,?_,by decide,by decide,by decide⟩
  intro t x
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [evol,ih,ih,ih]
    rcases (by omega : x%2=0 ∨ x%2=1) with even|odd
    · simp only [v,rule,even,show (x-1)%2=1 by omega,show (x+1)%2=1 by omega]; decide
    · simp only [v,rule,odd,show (x-1)%2=0 by omega,show (x+1)%2=0 by omega]; decide

end Rule30Submission.ReservoirGap
