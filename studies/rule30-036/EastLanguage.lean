import Ruliology.CellularAutomata.Rule30Realization
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

namespace Rule30Submission.EastLanguage
open Ruliology.CellularAutomata Rule30Jen

abbrev Four := Bool × Bool × Bool × Bool

def tick (l e : Bool) (x : Four) : Four :=
  (rule l x.1 x.2.1, rule x.1 x.2.1 x.2.2.1,
   rule x.2.1 x.2.2.1 x.2.2.2, rule x.2.2.1 x.2.2.2 e)

def Can : List Bool → Four → Prop
  | [], _ => True
  | z::w, u => ∃ e f : Bool, (tick true e u).1=z ∧ Can w (tick false f (tick true e u))

inductive Mode where
  | start | one | zero1 | zero2 | zero3 | zero4 | dead
deriving DecidableEq, Repr

def next : Mode → Bool → Mode
  | .dead, _ => .dead
  | .one, true => .dead
  | _, true => .one
  | .start, false | .one, false => .zero1
  | .zero1, false => .zero2
  | .zero2, false => .zero3
  | .zero3, false => .zero4
  | .zero4, false => .dead

def parse : Mode → List Bool → Mode
  | s, [] => s
  | s, z::w => parse (next s z) w

private def code (x : Four) := x.1.toNat + 2*x.2.1.toNat + 4*x.2.2.1.toNat + 8*x.2.2.2.toNat

private def bits : Mode → Nat
  | .start => 65535
  | .one => 35370
  | .zero1 => 55753
  | .zero2 => 55745
  | .zero3 => 39297
  | .zero4 => 4353
  | .dead => 0

private abbrev member (s : Mode) (x : Four) := (bits s).testBit (code x)=true

/-- Each entry is the entire nondeterministic image. The outer site may
take unrelated values on the two ticks. -/
private theorem transition (s : Mode) :
    ∀ (z : Bool) (v : Four), member (next s z) v ↔
      ∃ (u : Four) (e f : Bool), member s u ∧ (tick true e u).1=z ∧
        tick false f (tick true e u)=v := by
  cases s <;> decide +kernel

private theorem suffix (s : Mode) (w : List Bool) :
    (∃ u, member s u ∧ Can w u) ↔ parse s w ≠ .dead := by
  induction w generalizing s with
  | nil =>
    simp only [Can, and_true, parse]
    cases s <;> decide
  | cons z w ih =>
    change _ ↔ parse (next s z) w ≠ .dead
    rw [←ih]
    constructor
    · rintro ⟨u,mem,e,f,obs,rest⟩
      exact ⟨_,(transition s z _).mpr ⟨u,e,f,mem,obs,rfl⟩,rest⟩
    · rintro ⟨v,mem,rest⟩
      obtain ⟨u,e,f,belongs,obs,rfl⟩ := (transition s z v).mp mem
      exact ⟨u,belongs,e,f,obs,rest⟩

/-- Complete finite language at four eastern sites for the alternating drive.
The accepting states record a last one, or a current zero run of length 1..4. -/
theorem language (w : List Bool) : (∃ u, Can w u) ↔ parse .start w ≠ .dead := by
  have all_ : ∀ u : Four,member .start u := by decide
  rw [←suffix .start w]
  exact ⟨fun ⟨u, h⟩ => ⟨u, all_ u, h⟩, fun ⟨u, _, h⟩ => ⟨u, h⟩⟩

def slice (u : Nat→Int→Bool) (t : Nat) : Four := (u t 1,u t 2,u t 3,u t 4)

private theorem actual (u : Nat→Int→Bool)
    (law : ∀ t x,1≤x → x≤4 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) (t : Nat) :
    slice u (t+1)=tick (u t 0) (u t 5) (slice u t) := by
  unfold slice tick
  rw [law t 1 (by decide) (by decide), law t 2 (by decide) (by decide),
    law t 3 (by decide) (by decide), law t 4 (by decide) (by decide)]
  rfl

private theorem reads (u : Nat→Int→Bool)
    (law : ∀ t x,1≤x → x≤4 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1)))
    (w : List Bool) (a : Nat)
    (clock : ∀ j<w.length,u (a+2*j) 0=true ∧ u (a+2*j+1) 0=false)
    (trace : ∀ j : Fin w.length,u (a+2*j.val+1) 1=w[j.val]) : Can w (slice u a) := by
  induction w generalizing a with
  | nil => trivial
  | cons z w ih =>
    obtain ⟨b,c⟩:=clock 0 (by simp)
    simp at b c
    have mid := actual u law a
    have end_ := actual u law (a+1)
    rw [b] at mid
    rw [c,mid] at end_
    refine ⟨u a 5,u (a+1) 5,?_,?_⟩
    · rw [←mid]; simpa [slice] using trace ⟨0,by simp⟩
    · rw [←end_]
      apply ih
      · intro j small
        simpa only [show a+1+1+2*j=a+2*(j+1) by omega] using clock (j+1) (by simpa)
      · intro j
        simpa only [show a+1+1+2*j.val=a+2*(j.val+1) by omega,List.getElem_cons_succ] using
          trace ⟨j.val+1,by simp⟩

/-- An alternating window starting with black and ending at offset nine has a
black first neighbor on at least one of the five white samples (offset 1..9).
Only the first four eastern update equations are used. -/
theorem five_window (u : Nat→Int→Bool)
    (law : ∀ t x,1≤x → x≤4 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) (a : Nat)
    (clock : ∀ j<5,u (a+2*j) 0=true ∧ u (a+2*j+1) 0=false) :
    ∃ j<5,u (a+2*j+1) 1=true := by
  by_contra! all_
  let w := List.replicate 5 false
  have seen := reads u law w a (by simpa [w] using clock) (fun j=>by
    have cap : j.val<5 := by simp [w] at *
    rw [show w[j.val]=false by apply List.getElem_replicate]
    cases eq : u (a+2*j.val+1) 1
    · rfl
    · exact False.elim (all_ j.val cap eq))
  exact (language w).mp ⟨_,seen⟩ (by decide)


/-- The earlier square-pulse word cannot even be realized eventually on
these four sites. The free outer boundary is unrestricted at every tick. -/
theorem square_excluded (u : Nat→Int→Bool)
    (law : ∀ t x,1≤x → x≤4 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1)))
    (T : Nat) (alt : ∀ n,T≤n → u (2*n) 0=true ∧ u (2*n+1) 0=false) :
    ∃ n≥T,u (2*n+1) 1≠decide ((n+1).sqrt^2=n+1) := by
  let d := T+4
  let a := d*d
  have big : 4≤d := by dsimp [d]; omega
  have late : T≤a := by dsimp [d,a]; nlinarith
  have phases (j : Nat) (_ : j<5) :
      u (2*a+2*j) 0=true ∧ u (2*a+2*j+1) 0=false := by
    rw [←Nat.mul_add]
    exact alt (a+j) (by omega)
  obtain ⟨j,cap,on⟩:=five_window u law (2*a) phases
  refine ⟨a+j,by omega,?_⟩
  have root : (a+j+1).sqrt=d := by
    symm; apply Nat.eq_sqrt.mpr
    dsimp [a]; constructor <;> nlinarith
  rw [Nat.mul_add,on,root]
  have miss : d^2≠a+j+1 := by dsimp [a]; nlinarith
  simp [miss]

end Rule30Submission.EastLanguage
