import R028

namespace Rule30Submission.SourceDecoder
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.SourceMemory Rule30Submission.Collision

abbrev History := Nat → Field
def Genuine (u : History) := ∀ t i,u (t+1) i=rule (u t (i-1)) (u t i) (u t (i+1))
def emission (u : History) (t : Nat) (x : Int) := u t x && u t (x+1)
def Clear (v : Field) (R : Int) := ∀ x, R<x → v x=false

structure Packet where
  right : Int
  now : Field
  later : Field

def capture (u : History) (t : Nat) (R : Int) : Packet := ⟨R,emission u t,emission u (t+1)⟩

/-- Scan west with the two recovered cells immediately to the east as the state. -/
def recover (p q : Field) (x : Int) (b c : Bool) :=
  if b then p x else if c then !(q (x+1)) else xor (p (x-1)) (q x)

theorem decode_cell (u : History) (law : Genuine u) (t : Nat) (x : Int) :
    recover (emission u t) (emission u (t+1)) x (u t (x+1)) (u t (x+2))=u t x := by
  have update (i : Int) := law t i
  simp only [recover,emission,update,show x+1-1=x by omega,show x-1+1=x by omega,
    show x+1+1=x+2 by omega,show x+2-1=x+1 by omega]
  exact (by decide : ∀ l a b c d : Bool,
    (if b then a && b else if c then !(rule a b c && rule b c d)
      else xor (l && a) (rule l a b && rule a b c))=a) _ _ _ _ _

def scan (p : Packet) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 =>
    let s:=scan p n
    (recover p.now p.later (p.right-n) s.1 s.2,s.1)

def row (p : Packet) (x : Int) :=
  if x≤p.right then (scan p ((p.right-x).toNat+1)).1 else false

private theorem scan_spec (u : History) (law : Genuine u) (t : Nat) (R : Int)
    (end_ : Clear (u t) R) (n : Nat) :
    scan (capture u t R) n=(u t (R+1-n),u t (R+2-n)) := by
  induction n with
  | zero => simp [scan,end_ _ (by omega : R<R+1),end_ _ (by omega : R<R+2)]
  | succ n ih =>
    rw [scan,ih]
    change (recover (emission u t) (emission u (t+1)) (R-n) _ _,_)=_
    rw [show R+1-(n:Int)=R-n+1 by omega,show R+2-(n:Int)=R-n+2 by omega,decode_cell u law]
    rw [show R+1-((n+1:Nat):Int)=R-n by omega,show R+2-((n+1:Nat):Int)=R-n+1 by omega]

theorem row_exact (u : History) (law : Genuine u) (t : Nat) (R : Int) (end_ : Clear (u t) R) :
    row (capture u t R)=u t := by
  funext x
  change (if x≤R then (scan (capture u t R) ((R-x).toNat+1)).1 else false)=u t x
  split
  · rw [scan_spec u law t R end_]
    change u t (R+1-(((R-x).toNat+1:Nat):Int))=u t x
    exact congrArg (u t) (by omega)
  · exact (end_ x (by omega)).symm


theorem identified (u v : History) (hu : Genuine u) (hv : Genuine v) (t s : Nat) (R : Int)
    (rightU : Clear (u t) R) (rightV : Clear (v s) R)
    (a : emission u t=emission v s) (b : emission u (t+1)=emission v (s+1)) : u t=v s := by
  rw [←row_exact u hu t R rightU,←row_exact v hv s R rightV]
  rw [show capture u t R=capture v s R by simp [capture,a,b]]

private theorem from_row (u : History) (law : Genuine u) (t n : Nat) (x : Int) :
    evol (u t) n x=u (t+n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [evol,ih,ih,ih,show t+(n+1)=t+n+1 by omega,law]

theorem clear_next (u : History) (law : Genuine u) (t : Nat) (R : Int) (h : Clear (u t) R) :
    Clear (u (t+1)) (R+1) := by
  intro x right_
  rw [law,h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl

/-- No fine cells are supplied to this update. The six needed fine cells can
    all be read in a single right-to-left pass through the two bond snapshots. -/
def next (p : Packet) : Packet := ⟨p.right+1,p.later,bond (row p) 2⟩

theorem next_exact (u : History) (law : Genuine u) (t : Nat) (R : Int) (h : Clear (u t) R) :
    next (capture u t R)=capture u (t+1) (R+1) := by
  unfold next
  rw [row_exact u law t R h]
  have e : bond (u t) 2=emission u (t+1+1) := by
    funext x
    simp only [bond,emission,from_row u law,show t+2=t+1+1 by omega]
  rw [e]; rfl

def advance (p : Packet) : Nat → Packet
  | 0 => p
  | n+1 => next (advance p n)

theorem at_age (u : History) (law : Genuine u) (t : Nat) (R : Int) (h : Clear (u t) R) (n : Nat) :
    advance (capture u t R) n=capture u (t+n) (R+n) ∧ Clear (u (t+n)) (R+n) := by
  induction n with
  | zero => simpa [advance] using h
  | succ n ih =>
    simp only [advance,ih.1,next_exact u law _ _ ih.2,show t+(n+1)=t+n+1 by omega,
      show R+((n+1:Nat):Int)=R+n+1 by omega,true_and]
    exact clear_next u law _ _ ih.2

end Rule30Submission.SourceDecoder
