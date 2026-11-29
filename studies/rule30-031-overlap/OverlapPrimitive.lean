import NestBond

namespace Rule30Submission.OverlapPrimitive
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale

/-- The white-center mask used in RULE30-020, with time argument first. -/
def mask (t : Nat) (x : Int) := !cell t x && cell t (x+1)

def vertical (t : Nat) (x : Int) := cell t x && cell (t+1) x

private theorem gate_step (a b c d : Bool) :
    NestBond.gate a b c d =
      xor (xor d (b && rule a b c))
        (xor (!b && c) (!rule a b c && rule b c d)) := by decide +revert

/-- One common temporal primitive works in all four center transition phases. -/
theorem step (t : Nat) (x : Int) :
    response Q 2 t x =
      xor (xor (cell t (x+2)) (vertical t x)) (xor (mask t x) (mask (t+1) x)) := by
  rw [NestBond.actual,gate_step]
  simp only [vertical,mask,cell,show x+1-1=x by omega,show x+1+1=x+2 by omega]

/-- XOR on the half-open interval [t,t+n). -/
def window (f : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (window f t n) (f (t+n))

theorem window_step (t n : Nat) (x : Int) :
    window (fun u => response Q 2 u x) t n =
      xor (xor (window (fun u => cell u (x+2)) t n) (window (fun u => vertical u x) t n))
          (xor (mask t x) (mask (t+n) x)) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    simp only [window,show t+(n+1)=t+n+1 by omega]
    rw [ih,step]
    simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem window_congr (f g : Nat → Bool) (a b n : Nat)
    (h : ∀ j, j<n → f (a+j)=g (b+j)) : window f a n=window g b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [window,window,ih (fun j hj => h j (by omega)),h n (by omega)]

/-- On aligned periodic-center blocks the vertical term cancels at every tick.
    The only possible remaining correction from the immediate neighbor is the
    difference of the two endpoint mask differences. -/
theorem lagged (x : Int) (t p n : Nat) (per : ∀ u, t≤u → cell (u+p) x=cell u x) :
    xor (window (fun u => response Q 2 u x) t n) (window (fun u => response Q 2 u x) (t+p) n) =
      xor (xor (window (fun u => cell u (x+2)) t n) (window (fun u => cell u (x+2)) (t+p) n))
          (xor (xor (mask t x) (mask (t+p) x)) (xor (mask (t+n) x) (mask (t+p+n) x))) := by
  have aligned : window (fun u => vertical u x) (t+p) n=window (fun u => vertical u x) t n := by
    apply window_congr
    intro j hj
    simp only [vertical,show t+p+j=t+j+p by omega,show t+j+p+1=t+j+1+p by omega,
      per (t+j) (by omega),per (t+j+1) (by omega)]
  rw [window_step,window_step,aligned]
  simp [Bool.xor_left_comm,Bool.xor_comm]

/-- Starting at any black phase kills every endpoint mask when comparing
    successive complete candidate periods. -/
theorem black_blocks (x : Int) (t p : Nat) (black : cell t x=true)
    (per : ∀ u, t≤u → cell (u+p) x=cell u x) :
    xor (window (fun u => response Q 2 u x) t p) (window (fun u => response Q 2 u x) (t+p) p) =
      xor (window (fun u => cell u (x+2)) t p) (window (fun u => cell u (x+2)) (t+p) p) := by
  rw [lagged x t p p per]
  simp [mask,per (t+p) (by omega),per t (le_refl _),black]

/-- The same local Rule 30 cancellation seen from the western column. -/
theorem west_step (t : Nat) (x : Int) :
    cell t (x-2)=xor (vertical t x) (xor (cell t (x-1)) (cell (t+1) (x-1))) := by
  simp only [vertical,cell,show x-1-1=x-2 by omega,show x-1+1=x by omega]
  exact (by decide : ∀ l a b c : Bool, l=xor (b && rule a b c) (xor a (rule l a b))) _ _ _ _

private theorem west_window (t n : Nat) (x : Int) :
    window (fun u => cell u (x-2)) t n =
      xor (window (fun u => vertical u x) t n) (xor (cell t (x-1)) (cell (t+n) (x-1))) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    simp only [window,show t+(n+1)=t+n+1 by omega]
    rw [ih,west_step (t+n) x]; simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem black_left (t : Nat) (x : Int) (h : cell t x=true) :
    cell t (x-1) = !cell (t+1) x := by
  change _ = !rule _ _ _
  rw [h]; cases cell t (x-1) <;> rfl

/-- For every period block anchored at a black center phase, the entire
    distance-two western column has known parity: the parity of cyclic
    consecutive black pairs in the center word. -/
theorem western_blocks (x : Int) (t p k : Nat) (black : cell t x=true)
    (per : ∀ u, t≤u → cell (u+p) x=cell u x) :
    window (fun u => cell u (x-2)) (t+k*p) p = window (fun u => vertical u x) t p := by
  have shift (a : Nat) (ha : t≤a) : cell (a+k*p) x=cell a x :=
    periodic_mul (f:=fun u => cell u x) per k a ha
  have blackA : cell (t+k*p) x=true := (shift t (le_refl _)).trans black
  have blackB : cell (t+k*p+p) x=true := (per (t+k*p) (by omega)).trans blackA
  have equalEnds : cell (t+k*p) (x-1)=cell (t+k*p+p) (x-1) := by
    rw [black_left _ _ blackA,black_left _ _ blackB,show t+k*p+p+1=t+k*p+1+p by omega,
      per (t+k*p+1) (by omega)]
  rw [west_window,equalEnds,Bool.xor_self,Bool.xor_false]
  apply window_congr
  intro j _
  simp only [vertical,show t+k*p+j=t+j+k*p by omega,
    show t+j+k*p+1=t+j+1+k*p by omega,shift (t+j) (by omega),shift (t+j+1) (by omega)]

end Rule30Submission.OverlapPrimitive
