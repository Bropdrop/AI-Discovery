import R017

namespace Rule30Submission.Halves
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory

def C (t : Nat) := cell t 0
def mask (t : Nat) := !C t && cell t 1
def dc (t : Nat) := C (t+1) ^^ C t

private theorem left (t : Nat) : cell t (-1)=(dc t ^^ mask t) := by
  exact (by decide : ∀ l c r : Bool,l=((rule l c r ^^ c) ^^ (!c && r))) _ _ _

private theorem linear (z v : Field) : L (add z v)=add (L z) (L v) := by
  funext x; simp [L,three,add,Bool.xor_left_comm,Bool.xor_comm]

private theorem step (t : Nat) (x : Int) :
    cell (t+1) x=(L (cell t) x ^^ Q t x) := by
  exact (by decide : ∀ l c r : Bool,rule l c r=(three l c r ^^ (c && r))) _ _ _

-- Reflect the eastern sites for a common orientation. Put the center source on that side.
def side (east : Bool) (z : Field) : Field :=
  fun x => if x<0 then z (if east then -x else x) else false
def source (east : Bool) (t : Nat) : Field :=
  fun x => (side east (Q t) x) ^^ (decide (x=0) && east && Q t 0)
def edgeInput (t : Nat) : Field := fun x => decide (x= -1) && C t
def atZero (b : Bool) : Field := fun x => decide (x=0) && b
def extra (east : Bool) (t : Nat) := !east && dc t

theorem cut_step (east : Bool) (t : Nat) (x : Int) :
    side east (cell (t+1)) x =
      (L (side east (cell t)) x ^^ source east t x ^^ edgeInput t x ^^
       atZero (mask t) x ^^ atZero (extra east t) x) := by
  by_cases h : x < -1
  · have a : x-1<0 := by omega
    have b : x<0 := by omega
    have d : x+1<0 := by omega
    cases east <;> simp [side,source,edgeInput,atZero,a,b,d,
      decide_eq_false (by omega : x≠0),decide_eq_false (by omega : x≠ -1),step,L,three,
      show -x-1= -(x+1) by omega,show -x+1= -(x-1) by omega,
      Bool.xor_left_comm,Bool.xor_comm]
  by_cases m : x= -1
  · subst x
    cases east <;> simp [side,source,L,three,edgeInput,atZero,step,C,Bool.xor_left_comm,Bool.xor_comm]
  by_cases o : x=0
  · subst x
    cases east
    · simp [side,source,L,three,edgeInput,atZero,extra,left t,Bool.xor_left_comm,Bool.xor_comm]
    · simp [side,source,L,three,edgeInput,atZero,extra,Q,mask,C]
      cases cell t 0 <;> cases cell t 1 <;> decide
  · simp [side,source,L,three,edgeInput,atZero,o,m,show ¬x<0 by omega,
      show ¬x-1<0 by omega,show ¬x+1<0 by omega]

def drive (v : Nat → Field) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (drive v n)) (v n)

def halfSum (B : Nat) (east : Bool) := drive (fun n => source east (B+n))
def crossing (B : Nat) := drive (fun n => edgeInput (B+n))
def central (b : Nat → Bool) := drive (fun n => atZero (b n))
def total (b : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => total b n ^^ b n

private theorem central_read (b : Nat → Bool) (n : Nat) : central b n 0=total b n := by
  have mi (k : Nat) : ∀ x : Int, central b k (-x)=central b k x := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro x
      change (three (central b k (-x-1)) (central b k (-x)) (central b k (-x+1)) ^^
        atZero (b k) (-x))=_
      rw [show -x-1= -(x+1) by omega,show -x+1= -(x-1) by omega,ih,ih,ih]
      simp [central,drive,add,L,three,atZero,Bool.xor_left_comm,Bool.xor_comm]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (three (central b n (-1)) (central b n 0) (central b n 1) ^^ b n)=_
    rw [mi n 1,ih]
    simp [total,three,Bool.xor_comm]

private theorem spread (B : Nat) (east : Bool) (n : Nat) :
    side east (cell (B+n)) = add (add (add (add (run (side east (cell B)) n) (halfSum B east n))
      (crossing B n)) (central (fun t => mask (B+t)) n)) (central (fun t => extra east (B+t)) n) := by
  induction n with
  | zero => funext x; simp [run,halfSum,crossing,central,drive,add]
  | succ n ih =>
    funext x
    rw [show B+(n+1)=B+n+1 by omega,cut_step,ih]
    simp only [linear,halfSum,crossing,central,drive,run,add]
    simp [Bool.xor_comm,Bool.xor_left_comm]

theorem half_read (B n : Nat) (east : Bool) :
    halfSum B east n 0 = (run (side east (cell B)) n 0 ^^ crossing B n 0 ^^
      total (fun t => mask (B+t)) n ^^ total (fun t => extra east (B+t)) n) := by
  have e := congrFun (spread B east n) 0
  simp only [add,central_read] at e
  change false=_ at e
  revert e
  exact (by decide : ∀ a b c d e : Bool,false=((((a ^^ b) ^^ c) ^^ d) ^^ e) →
    b=(((a ^^ c) ^^ d) ^^ e)) _ _ _ _ _

private theorem extra_read (B n : Nat) (east : Bool) :
    total (fun t => extra east (B+t)) n = (!east && (C (B+n) ^^ C B)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    cases east <;> simp [extra,dc,Bool.xor_comm,Bool.xor_left_comm,Nat.add_assoc]

theorem combined (B n : Nat) :
    (halfSum B false n 0 ^^ halfSum B true n 0) =
    (run (side false (cell B)) n 0 ^^ run (side true (cell B)) n 0 ^^
      C (B+n) ^^ C B) := by
  rw [half_read,half_read,extra_read,extra_read]
  simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem source_partition (t : Nat) (x : Int) :
    Q t x = (source false t x ^^ source true t (-x)) := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [source,side,h,show ¬0<x by omega,show x≠0 by omega]
  · subst x; simp [source,side]
  · simp [source,side,h,show ¬x<0 by omega,show x≠0 by omega]

theorem split_net (B n : Nat) (x : Int) :
    net B n x = (halfSum B false n x ^^ halfSum B true n (-x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (three _ _ _ ^^ Q (B+n) x) = (halfSum B false (n+1) x ^^ halfSum B true (n+1) (-x))
    rw [source_partition,ih,ih,ih]
    simp [halfSum,drive,add,L,three,show -x-1= -(x+1) by omega,
      show -x+1= -(x-1) by omega,Bool.xor_left_comm,Bool.xor_comm]

theorem common_term_nonperiodic (B : Nat) (hc : EventuallyPeriodic C) :
    ¬EventuallyPeriodic (total (fun t => mask (B+t))) := by
  intro ht
  obtain ⟨S,p,hp,per⟩ := ht
  have wm : EventuallyPeriodic mask := by
    refine ⟨B+S,p,hp,?_⟩
    intro t h
    obtain ⟨k,eq⟩ : ∃ k,t=B+k := ⟨t-B,by omega⟩
    subst t
    have a := per k (by omega)
    have b := per (k+1) (by omega)
    rw [show k+1+p=k+p+1 by omega,total,total,a] at b
    rw [Nat.add_assoc]
    exact Bool.xor_right_inj.mp b
  obtain ⟨T,P,hP,c,m⟩ := common_period hc wm
  apply jen 0 (-1) (by decide) ⟨hc,?_⟩
  refine ⟨T,P,hP,fun t h => ?_⟩
  simp only [left,dc,show t+P+1=t+1+P by omega,c t h,c (t+1) (by omega),m t h]

end Rule30Submission.Halves
