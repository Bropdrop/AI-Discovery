import CentralFork

namespace Rule30Submission.BlackRunFlip
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.SourceDecoder Rule30Submission.CentralFork Rule30Submission.CounterLift

private structure Strip where
  left : Bool
  mid : Bool
  right : Bool

private def advance (s : Strip) (d : Bool) : Strip :=
  ⟨rule true s.left s.mid, rule s.left s.mid s.right, rule s.mid s.right d⟩

private def walk (s : Strip) (d : Nat→Bool) : Nat → Strip
  | 0 => s
  | n+1 => advance (walk s d n) (d n)

private def frame (u : History) (x : Int) (t : Nat) : Strip :=
  ⟨u t (x+1),u t (x+2),u t (x+3)⟩

private theorem follows (u : History) (law : Genuine u) (x : Int) (T : Nat)
    (black : ∀ j<4,u (T+j) x=true) (n : Nat) (room : n≤4) :
    frame u x (T+n)=walk (frame u x T) (fun j=>u (T+j) (x+4)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,←ih (by omega)]
    simp only [frame,advance,show T+(n+1)=T+n+1 by omega,law (T+n) (x+1),law (T+n) (x+2),
      law (T+n) (x+3),show x+1-1=x by omega,show x+1+1=x+2 by omega,show x+2-1=x+1 by omega,
      show x+2+1=x+3 by omega,show x+3-1=x+2 by omega,show x+3+1=x+4 by omega,black n (by omega)]

def code (a b c d e : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat

def language (a b c d e : Bool) := (3523608884:Nat).testBit (code a b c d e)

private theorem model (s : Strip) (d : Nat→Bool) :
    language (walk s d 0).mid (walk s d 1).mid (walk s d 2).mid (walk s d 3).mid (walk s d 4).mid=true := by
  cases s with
  | mk a b c =>
    simp only [walk]
    generalize d 0=w
    generalize d 1=x
    generalize d 2=y
    generalize d 3=z
    decide +revert

/-- The time word on the second eastern cell, driven by the first four
    black center ticks. Earliest time is the least significant bit. -/
theorem east_word (u : History) (law : Genuine u) (x : Int) (T : Nat)
    (black : ∀ j<4,u (T+j) x=true) :
    let f:=fun j=>u (T+j) (x+2)
    language (f 0) (f 1) (f 2) (f 3) (f 4)=true := by
  have h (j : Nat) (hj : j≤4) : u (T+j) (x+2)=(walk (frame u x T) (fun i=>u (T+i) (x+4)) j).mid :=
    congrArg Strip.mid (follows u law x T black j hj)
  dsimp only
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  exact model _ _

private theorem complementary (a b c d e : Bool) :
    ¬(language a b c d e=true ∧ language (!a) (!b) (!c) (!d) (!e)=true) := by decide +revert

private theorem black_read (u : History) (law : Genuine u) (x : Int) (t : Nat)
    (c : u t x=true) (d : u (t+1) x=true) : block u x t= !(u t (x+2)) := by
  rw [extraction u law,c,d]
  cases u t (x+1) <;> cases u t (x+2) <;> rfl

/-- Two genuine histories sharing six black cells in their observed columns
    must have at least one equal two-tick correction among the five starts. -/
theorem equal_read (u v : History) (gu : Genuine u) (gv : Genuine v)
    (x y : Int) (A B : Nat) (blackU : ∀ j<6,u (A+j) x=true)
    (blackV : ∀ j<6,v (B+j) y=true) :
    ∃ j<5,block u x (A+j)=block v y (B+j) := by
  have hu:=east_word u gu x A (fun j hj=>blackU j (by omega))
  have hv:=east_word v gv y B (fun j hj=>blackV j (by omega))
  by_contra! diff
  have flip (j : Nat) (hj : j<5) : v (B+j) (y+2)= !u (A+j) (x+2) := by
    have h:=diff j hj
    rw [black_read u gu x _ (blackU _ (by omega)) (by rw [Nat.add_assoc]; exact blackU _ (by omega)),
        black_read v gv y _ (blackV _ (by omega)) (by rw [Nat.add_assoc]; exact blackV _ (by omega))] at h
    exact (by decide : ∀ a b : Bool, (!a)≠(!b) → b= !a) _ _ h
  dsimp only at hu hv
  rw [flip 0 (by decide),flip 1 (by decide),flip 2 (by decide),flip 3 (by decide),flip 4 (by decide)] at hv
  exact complementary _ _ _ _ _ ⟨hu,hv⟩

/-- At two black runs in the actual singleton, one of the five lagged
    nonlinear corrections is zero at the observed stationary site. -/
theorem lagged_zero (x : Int) (t P : Nat) (a : ∀ j<6,cell (t+j) x=true)
    (b : ∀ j<6,cell (t+P+j) x=true) :
    ∃ j<5, Rule30Submission.Scale.response (Rule30Submission.AncestralTest.lagged P) 2 (t+j) x=false := by
  obtain ⟨j,hj,e⟩:=equal_read cell cell (fun _ _=>rfl) (fun _ _=>rfl) x x t (t+P) a b
  refine ⟨j,hj,?_⟩
  let Q:=Rule30Submission.SourceMemory.Q
  have sum:=Rule30Submission.Region.linear (fun s=>Q (s+P)) Q 2 (t+j) x
  rw [show t+P+j=t+j+P by omega] at e
  change Rule30Submission.Scale.response Q 2 (t+j) x=Rule30Submission.Scale.response Q 2 (t+j+P) x at e
  change Rule30Submission.Scale.response (Rule30Submission.AncestralTest.lagged P) 2 (t+j) x = _ at sum
  rw [sum,e]
  have later : Rule30Submission.Scale.response (fun s=>Q (s+P)) 2 (t+j) x =
      Rule30Submission.Scale.response Q 2 (t+j+P) x := by
    simp only [Rule30Submission.NestTransfer.block,show t+j+1+P=t+j+P+1 by omega]
  rw [later,Bool.xor_self]

def seed (n : Nat) (x : Int) := decide (-(5:Int)≤x ∧ x≤5) && n.testBit (x+5).toNat

private theorem bounded_seed (n : Nat) : Bounded (seed n) := by
  refine ⟨5,?_⟩
  intro x h
  simp [seed,show ¬(-(5:Int)≤x ∧ x≤5) by omega]

/-- Five center ticks do permit four opposite readings on actual evolutions
    from the stated finite seeds. -/
theorem sharp :
    Bounded (seed 490) ∧ Bounded (seed 107) ∧
    (∀ i : Fin 5, evol (seed 490) i.val 0=true ∧ evol (seed 107) i.val 0=true) ∧
    (∀ i : Fin 4, block (evol (seed 490)) 0 i.val≠block (evol (seed 107)) 0 i.val) := by
  exact ⟨bounded_seed _,bounded_seed _,by decide +kernel⟩

end Rule30Submission.BlackRunFlip
