import Reservoir

namespace Rule30Submission.InteriorGains

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth (Row next)
open Rule30Submission.FiniteGrowth (inverse marker)

/-- Read from east to west, starting at z. -/
def word (f : Row) : Nat → Int → List Bool
  | 0, _ => []
  | n+1, z => f z :: word f n (z-1)

private theorem split_word (f : Row) (j k : Nat) (z : Int) :
    word f (j+k) z = word f j z ++ word f k (z-(j : Int)) := by
  induction j generalizing z with
  | zero => simp [word]
  | succ j ih =>
    rw [Nat.succ_add, word, word, ih]
    rw [show z-1-(j : Int)=z-((j+1 : Nat) : Int) by omega]
    rfl

private theorem drop_word (f : Row) (j k : Nat) (z : Int) :
    (word f (j+k) z).drop j = word f k (z-(j : Int)) := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add, word, List.drop_succ_cons, ih]
    congr 1 <;> omega

/-- Invert the measured word using the two actual input cells east of it. -/
private theorem undo (f : Row) (n : Nat) (z : Int) :
    word f n z = inverse (f (z+2)) (f (z+1)) (word (next f) n (z+1)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have head : xor (next f (z+1)) (f (z+1) || f (z+2)) = f z := by
      unfold next rule
      rw [show z+1-1=z by omega, show z+1+1=z+2 by omega]
      cases f z <;> cases f (z+1) <;> cases f (z+2) <;> rfl
    rw [word, word, inverse, head]
    have tail := ih (z-1)
    rw [show z-1+2=z+1 by omega, show z-1+1=z by omega] at tail
    rw [show z+1-1=z by omega, tail]

def wordA := [false,false,true,true,true,true,false,false,false,true]
def wordB := [false,true,false,true,true,true,false,false,false,true]
def extra := [false,false,true]
def Safe (w : List Bool) := w=wordA ∨ w=wordB
def Terminal (f : Row) (b : Int) := Safe (word f 10 (b+9))
def Gate (f : Row) (b : Int) := word f 5 (b+4) = marker
def Fresh (f : Row) (b : Int) := word f 3 (b+2) = extra

private theorem transitions (a c : Bool) (w : List Bool) (safe : Safe w) :
    (inverse a c w).drop 8 = [true,false] ∧ Safe ((inverse a c w).drop 3 ++ extra) := by
  rcases safe with h | h <;> subst w <;> cases a <;> cases c <;> (constructor <;> first | rfl | (unfold Safe; decide))

theorem terminal_gate (f : Row) (b : Int) (terminal : Terminal f b) : Gate f b := by
  have tail := drop_word f 5 5 (b+9)
  rw [show b+9-((5 : Nat) : Int)=b+4 by omega] at tail
  change word f 5 (b+4)=marker
  rw [←tail]
  rcases terminal with h | h <;> rw [h] <;> rfl

/-- The terminal window forces exactly the two overlapping gate bits. Supplying the
three fresh bits also propagates the terminal-window condition to the previous tick. -/
theorem one_back (f : Row) (b : Int) (terminal : Terminal (next f) b) :
    (Gate f (b-4) ↔ Fresh f (b-4)) ∧ (Fresh f (b-4) → Terminal f (b-4)) := by
  have prev := undo f 10 (b+8)
  rw [show b+8+1=b+9 by omega] at prev
  obtain ⟨two,seven⟩ := transitions (f (b+8+2)) (f (b+9)) _ terminal
  rw [←prev] at two seven
  rw [drop_word f 8 2 (b+8), show b+8-((8 : Nat) : Int)=b by omega] at two
  rw [drop_word f 3 7 (b+8), show b+8-((3 : Nat) : Int)=b+5 by omega] at seven
  have gateSplit := split_word f 2 3 b
  have safeSplit := split_word f 7 3 (b+5)
  rw [show b+5-((7 : Nat) : Int)=b-2 by omega] at safeSplit
  change word f 2 b = [true,false] at two
  unfold Gate Fresh Terminal
  rw [show b-4+4=b by omega, show b-4+2=b-2 by omega, show b-4+9=b+5 by omega]
  rw [gateSplit, two, safeSplit]
  constructor
  · change ([true,false] ++ _ = [true,false] ++ extra) ↔ _
    simp
  · intro fresh
    rwa [fresh]

/-- The n earlier tests end one tick before age a+n and move four sites west per tick. -/
def Back (test : Row → Int → Prop) (x : Row) (a : Nat) : Nat → Int → Prop
  | 0, _ => True
  | n+1, b => test (evol x (a+n)) (b-4) ∧ Back test x a n (b-4)

theorem history_iff (x : Row) (a n : Nat) (b : Int)
    (terminal : Terminal (evol x (a+n)) b) : Back Gate x a n b ↔ Back Fresh x a n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    obtain ⟨pair,carry⟩ := one_back (evol x (a+n)) b terminal
    constructor
    · rintro ⟨gate,prior⟩
      have fresh := pair.mp gate
      exact ⟨fresh,(ih (b-4) (carry fresh)).mp prior⟩
    · rintro ⟨fresh,prior⟩
      exact ⟨pair.mpr fresh,(ih (b-4) (carry fresh)).mpr prior⟩

open Rule30Submission.CheckerboardGrowth (scan Matches four)

/-- Even an empty initial patch gains three alternating cells at a 10001 gate. -/
private theorem grow (f : Row) (b : Int) (w : Nat) (gate : Gate f b)
    (start : Matches f w (b-1) true) : Matches (next f) (w+3) (b+3) true := by
  have e4 : b+4-1=b+3 := by omega
  have e3 : b+3-1=b+2 := by omega
  have e2 : b+2-1=b+1 := by omega
  have e1 : b+1-1=b := by omega
  have bits : f (b+4)=true ∧ f (b+3)=false ∧ f (b+2)=false ∧ f (b+1)=false ∧ f b=true := by
    simpa [Gate,word,marker,e4,e3,e2,e1] using gate
  obtain ⟨z4,z3,z2,z1,z0⟩ := bits
  cases w with
  | zero =>
    simp [Matches,scan,next,rule,e3,e2,e1,show b+3+1=b+4 by omega,
      show b+2+1=b+3 by omega,show b+1+1=b+2 by omega,z4,z3,z2,z1,z0]
  | succ w =>
    apply (four f (b+3) w z3 (by rwa [show b+3+1=b+4 by omega])).mpr
    rw [show b+3-3=b by omega, show b+3-2=b+1 by omega,e3,show b+3-4=b-1 by omega]
    exact ⟨⟨z0,z1,z2⟩,start⟩

private theorem gate_chain_width (x : Row) (a h : Nat) (b : Int)
    (last : Gate (evol x (a+h)) b) (past : Back Gate x a h b) :
    Matches (evol x (a+h+1)) (3*(h+1)) (b+3) true := by
  induction h generalizing b with
  | zero => exact grow _ b 0 last rfl
  | succ h ih =>
    have earlier := ih (b-4) past.1 past.2
    rw [show b-4+3=b-1 by omega] at earlier
    rw [Nat.mul_succ]
    exact grow _ b _ last earlier

/-- An H-tick history of fresh triples before a protected terminal gate forces
a checkerboard of at least 3(H+1) cells on the next row, for any starting row. -/
theorem protected_chain_width (x : Row) (a h : Nat) (b : Int)
    (terminal : Terminal (evol x (a+h)) b) (fresh : Back Fresh x a h b) :
    Matches (evol x (a+h+1)) (3*(h+1)) (b+3) true :=
  gate_chain_width x a h b (terminal_gate _ _ terminal) ((history_iff x a h b terminal).mpr fresh)

end Rule30Submission.InteriorGains
