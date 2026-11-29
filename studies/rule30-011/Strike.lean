import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.Strike
open Ruliology.CellularAutomata Rule30Jen Rule30Window

def gate (a b c d : Bool) := (a == b) && (c || d)

/-- Split the actual nonlinear difference before multiplying the two
one-tick transfer matrices. The first two discrepancies occur as one parity. -/
theorem compressed (a b c d A B C D : Bool) :
    xor (gate a b c d) (gate A B C D) =
    xor ((c || d) && xor (xor a A) (xor b B))
      ((A == B) && xor ((!d) && xor c C) ((!C) && xor d D)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases A <;> cases B <;> cases C <;> cases D <;> rfl

def advance (x : Nat) := x ^^^ ((x >>> 1) ||| (x >>> 2))
def run : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => advance (run n x)
def block (n : Nat) (v : BitVec 8) := (run n (v.toNat <<< 1)).testBit 0

theorem actual_local_step (x i : Nat) : (advance x).testBit i =
    rule (x.testBit i) (x.testBit (i+1)) (x.testBit (i+2)) := by
  simp only [advance,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,rule]
  rw [Nat.add_comm 1 i,Nat.add_comm 2 i]

theorem carry (n x : Nat) : run n (x ^^^ 1)=run n x ^^^ 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run,ih,advance,Nat.shiftRight_xor_distrib,show 1 >>> 1=0 by decide,show 1 >>> 2=0 by decide,Nat.xor_zero]
    rw [Nat.xor_right_comm]

theorem two_tick_null (x : BitVec 8) : block 2 (x ^^^ 3)=block 2 x := by
  revert x; decide +kernel

/-- Actual eight-neighbor windows of a single archived suffix lag. Bit i
is right-depth 4369-i. The fixed row origin in the kit is at -s. -/
def window (s : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (row s s >>> (2*s-4369))
def probes := [0,5,8,9,10,11]
def observed : List (BitVec 8 × BitVec 8) :=
  [(179,75),(253,6),(100,248),(251,233),(171,93),(27,139)]

theorem window_cell (s i : Nat) (aged : 4369≤2*s) (small : i<8) :
    (window s).getLsbD i = cell s ((s:ℤ)-4369+i) := by
  simp only [window,BitVec.getLsbD_ofNat,decide_eq_true small,Bool.true_and,Nat.testBit_shiftRight]
  rw [row_testBit _ _ le_rfl]
  congr 1; omega

set_option maxRecDepth 50000 in
theorem singleton_probes :
    probes.map (fun k => (window (2450+4*k),window (2450+4*k+384)))=observed := by decide +kernel

def sameResponse (v : BitVec 8) (p : BitVec 8 × BitVec 8) :=
  xor (block 4 (p.1 ^^^ v)) (block 4 (p.2 ^^^ v)) == xor (block 4 p.1) (block 4 p.2)

set_option maxRecDepth 50000 in
theorem four_tick_null (v : BitVec 8) : observed.all (sameResponse v) = true ↔ v=0 := by
  revert v; decide +kernel

/-- Translate the compressed update into the original local rule. -/
theorem squared (l a b c d : Bool) :
    rule (rule l a b) (rule a b c) (rule b c d)=xor l (gate a b c d) := by
  cases l <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

def atRay (p k : Nat) := cell (2*p+2+2*k) (-(2*(p:ℤ))+2*k)
private theorem read_ray (p k : Nat) :
    atRay p k=(row (2*p+2+2*k) (2*p+2+2*k)).testBit (2+4*k) := by
  unfold atRay; rw [row_testBit _ _ le_rfl]; congr 1; omega

/- The overlap terms for the two archived cross-scale masks all vanish,
and their four residual terms have odd parity. -/
set_option maxRecDepth 90000 in
theorem qualified_cross_scale :
    (atRay 196 196=atRay 2116 196 ∧ atRay 580 580=atRay 2116 580) ∧
    (atRay 324 324=atRay 4164 324 ∧ atRay 1092 1092=atRay 4164 1092) ∧
    xor (xor (atRay 2116 196) (atRay 2116 580))
        (xor (atRay 4164 324) (atRay 4164 1092))=true := by
  simp only [read_ray]
  decide +kernel

abbrev Row := Nat → Bool

def once (f : Row) : Row := fun i => rule (f i) (f (i+1)) (f (i+2))
def diff (f g : Row) : Row := fun i => xor (f i) (g i)

def transfer (f g z : Row) : Row := fun i =>
  xor (z i) (xor ((f (i+3) || f (i+4)) && xor (z (i+1)) (z (i+2)))
    ((g (i+1) == g (i+2)) && xor ((!f (i+4)) && z (i+3)) ((!g (i+3)) && z (i+4))))

theorem propagate (f g : Row) : diff (once (once f)) (once (once g)) = transfer f g (diff f g) := by
  funext i
  simp only [diff,once,transfer,Nat.add_assoc]
  rw [squared,squared,←compressed]
  generalize f i=l; generalize g i=L
  generalize gate (f (i+1)) (f (i+2)) (f (i+3)) (f (i+4))=x
  generalize gate (g (i+1)) (g (i+2)) (g (i+3)) (g (i+4))=y
  cases l <;> cases L <;> cases x <;> cases y <;> rfl

end Rule30Submission.Strike
