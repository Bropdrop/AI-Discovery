import TileTransfer
import WestPhase

namespace Rule30Submission.TileRepeat
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.MovingEval Rule30Submission.TileTransfer
open Rule30Submission.Sieve

def eastPattern (t : Nat) (x : Int) : Prop :=
  cell t (x-1)=true ∧ cell t x=true ∧ cell t (x+1)=false

def westPattern (t : Nat) (x : Int) : Prop :=
  cell t (x-1)=true ∧ cell t x=false ∧ cell t (x+1)=true ∧ cell t (x+2)=true

private def packed (t : Nat) (x : Int) : Bool :=
  if x < -(t:Int) then false else (Rule30Window.row t t).testBit (x+t).toNat

private theorem exact_cell (t : Nat) (x : Int) : cell t x=packed t x := by
  by_cases hx : x< -(t:Int)
  · simp [packed,hx,cell_eq_false_of_lt t x hx]
  · simp only [packed,ite_eq_right hx,Rule30Window.row_testBit t t (Nat.le_refl t),
      Int.toNat_of_nonneg (by omega : 0≤x+t),add_sub_cancel_right]

private theorem east_phase (k j : Nat) (hj : j≤7) : R j (8+128*k)=R j 8 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 8+128*(k+1)=(8+128*k)+128 by omega]
    exact ((per_mono_le hj (per_R_periodic 7)) _).trans ih

private theorem west_phase (k j : Nat) (hj : j≤18) : D j (282+256*k)=D j 282 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 282+256*(k+1)=(282+256*k)+256 by omega,WestPhase.shift j _ hj (by omega),ih]

/-- The eastern 110 word repeats at one fixed boundary depth on an aligned
    sequence of even ages. The anchor x names the middle cell. -/
theorem east_word (k : Nat) :
    let t := 8+128*k
    eastPattern t ((t:Int)-6) := by
  let t := 8+128*k
  change cell t ((t:Int)-6-1)=true ∧ cell t ((t:Int)-6)=true ∧ cell t ((t:Int)-6+1)=false
  rw [show (t:Int)-6-1=(t:Int)-7 by omega,show (t:Int)-6+1=(t:Int)-5 by omega]
  change R 7 t=true ∧ R 6 t=true ∧ R 5 t=false
  dsimp only [t]
  rw [east_phase k 7 (by decide),east_phase k 6 (by decide),east_phase k 5 (by decide)]
  simp only [R,exact_cell]
  decide +kernel

/-- The western 1011 word repeats at a fixed boundary depth after the checked
    western settling age. The anchor x names the second cell. -/
theorem west_word (k : Nat) :
    let t := 282+256*k
    westPattern t (10-(t:Int)) := by
  let t := 282+256*k
  change cell t (10-(t:Int)-1)=true ∧ cell t (10-(t:Int))=false ∧
    cell t (10-(t:Int)+1)=true ∧ cell t (10-(t:Int)+2)=true
  rw [show 10-(t:Int)-1=9-(t:Int) by omega,show 10-(t:Int)+1=11-(t:Int) by omega,
    show 10-(t:Int)+2=12-(t:Int) by omega]
  change D 9 t=true ∧ D 10 t=false ∧ D 11 t=true ∧ D 12 t=true
  dsimp only [t]
  rw [west_phase k 9 (by decide),west_phase k 10 (by decide),
    west_phase k 11 (by decide),west_phase k 12 (by decide)]
  simp only [D,exact_cell]
  decide +kernel

def actualField (i : Site) : State :=
  (bit (Q (16+i.2) (12-(i.1:Int))),0)

private def fastField (i : Site) : State :=
  let t := 16+i.2
  let x : Int := 12-(i.1:Int)
  (bit (packed t x && packed t (x+1)),0)

/-- At age 16 the adjacent four-by-four tiles with eastern anchors 12 and 8
    both return 11, providing a genuine counterexample to propagation of
    the level-one adjacent-full exclusion to level two. -/
theorem adjacent_full :
    tile actualField 2 (0,0)=(1,1) ∧ tile actualField 2 (1,0)=(1,1) := by
  have h : actualField=fastField := by
    funext i; simp [actualField,fastField,Q,exact_cell]
  rw [h]
  decide +kernel

end Rule30Submission.TileRepeat
