import R031

namespace Rule30Submission.OverlapOrbit
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift Rule30Submission.SourceMemory
open Rule30Submission.Scale Rule30Submission.AncestralSymmetric

private abbrev Word := BitVec 12

/-- A full pair of cyclic temporal columns. Left-permutivity uniquely
    extends it one site west with no choice of any further source bits. -/
private def west (v : Word × Word) : Word × Word :=
  (v.1.rotateRight 1 ^^^ (v.1 ||| v.2),v.1)

private def walk : Nat → Word × Word
  | 0 => (845,2677)
  | n+1 => west (walk n)

private theorem closes : walk 138=walk 0 := by decide +kernel

private def pair (x : Int) := walk ((-x)%138).toNat

private theorem backward (x : Int) : pair (x-1)=west (pair x) := by
  let j:=((-x)%138).toNat
  change walk ((-(x-1))%138).toNat=west (walk j)
  by_cases end_ : j=137
  · have wrap : ((-(x-1))%138).toNat=0 := by dsimp [j] at end_; omega
    rw [wrap,end_]; exact closes.symm
  · rw [show ((-(x-1))%138).toNat=j+1 by dsimp [j] at *; omega,walk]

def field (t : Nat) (x : Int) := (pair x).1.getLsbD (t%12)

private theorem rotate (v : Word) (t : Nat) :
    (v.rotateRight 1).getLsbD (t%12)=v.getLsbD ((t+1)%12) := by
  rw [BitVec.getLsbD_rotateRight_of_lt (by decide : 1<12)]
  split
  · congr 1; omega
  · rw [decide_eq_true (by omega : t%12<12),Bool.true_and]
    congr 1; omega

theorem update (t : Nat) (x : Int) :
    field (t+1) x=rule (field t (x-1)) (field t x) (field t (x+1)) := by
  have left_ := congrArg Prod.fst (backward x)
  have right_ := congrArg Prod.snd (backward (x+1))
  change (pair (x-1)).1=(pair x).1.rotateRight 1 ^^^ ((pair x).1 ||| (pair x).2) at left_
  change (pair (x+1-1)).2=(pair (x+1)).1 at right_
  rw [show x+1-1=x by omega] at right_
  simp only [field,rule,left_,BitVec.getLsbD_xor,BitVec.getLsbD_or,rotate,right_]
  exact (by decide : ∀ a b c : Bool, a=xor (xor a (b || c)) (b || c)) _ _ _

def seedRow := field 0

theorem history (t : Nat) (x : Int) : evol seedRow t x=field t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [evol,ih,ih,ih,update]

theorem spatial (t : Nat) (x : Int) : field t (x+138)=field t x := by
  simp only [field,pair,show (-(x+138))%138=(-x)%138 by omega]

def delta (v : Row) (P t : Nat) (x : Int) := xor (evol v (t+P) x) (evol v t x)
def qdelta (v : Row) (P t : Nat) (x : Int) := xor (bond v (t+P) x) (bond v t x)

private theorem force (v : Row) (P t : Nat) (x : Int) :
    delta v P (t+1) x=xor (L (delta v P t) x) (qdelta v P t x) := by
  simp only [delta,qdelta,bond,L,three,show t+1+P=t+P+1 by omega,evol,rule]
  exact (by decide : ∀ a b c l m r : Bool, xor (xor a (b || c)) (xor l (m || r))=
    xor (xor (xor a l) (xor (xor b m) (xor c r))) (xor (b && c) (m && r))) _ _ _ _ _ _

/-- The center has period six while the two distance-two discrepancies
    differ at every tick on lag six modulo twelve. -/
theorem signature (m t : Nat) :
    let P:=12*m+6
    delta seedRow P t 0=false ∧ xor (delta seedRow P t (-2)) (delta seedRow P t 2)=true := by
  have c : (pair 0).1=845 := by decide +kernel
  have w : (pair (-2)).1=2738 := by decide +kernel
  have e : (pair 2).1=3158 := by decide +kernel
  simp only [delta,history,field,c,w,e,show (t+(12*m+6))%12=(t%12+6)%12 by omega]
  generalize ht:t%12=j
  have hj : j<12 := by omega
  interval_cases j <;> decide

private theorem assemble (v : Row) (P t : Nat)
    (z : delta v P t 0=false) (z' : delta v P (t+2) 0=false)
    (z'' : delta v P (t+4) 0=false)
    (mix : xor (delta v P (t+2) (-2)) (delta v P (t+2) 2)=true) :
    delta v P t 0=false ∧ balanced (delta v P) t 0=true ∧
      response (qdelta v P) 2 (t+2) 0=true := by
  have b : balanced (delta v P) t 0=true := by
    change xor (xor (delta v P (t+4) 0) (delta v P t 0))
      (xor (delta v P (t+2) (-2)) (delta v P (t+2) 2))=true
    rw [z'',z,mix]; decide
  have c:=LiveFilter.correction _ _ (force v P) t 0
  simp only [z,z',b,Bool.false_xor] at c
  exact ⟨z,b,c.symm⟩

/-- The same nonlinear orbit at two different ages. Every rolling symmetric
    reading and its genuine two-tick source correction are both one, while
    the lagged stationary center is zero forever. No parity of starts is omitted. -/
theorem all_starts (m t : Nat) :
    let P:=12*m+6
    delta seedRow P t 0=false ∧ balanced (delta seedRow P) t 0=true ∧
      response (qdelta seedRow P) 2 (t+2) 0=true := by
  exact assemble _ _ _ (signature m t).1 (signature m (t+2)).1 (signature m (t+4)).1
    (signature m (t+2)).2

/-- Finite causally exact truncations, allowing the requested finite window and
    lag to be chosen independently. The support may grow with that window. -/
theorem finite_window (m H : Nat) :
    let P:=12*m+6
    ∃ v : Row, Bounded v ∧ v 0=true ∧ v 1=true ∧ ∀ t≤H,
      delta v P t 0=false ∧ balanced (delta v P) t 0=true ∧
      response (qdelta v P) 2 (t+2) 0=true := by
  let P:=12*m+6
  let C:=H+P+4
  let v : Row := fun x=>if -(C:Int)≤x ∧ x≤C then seedRow x else false
  have same (x : Int) (hi : -(C:Int)≤x) (lo : x≤C) : v x=seedRow x :=
    ite_eq_left ⟨hi,lo⟩
  have local_ (s : Nat) (x : Int) (hi : -(C:Int)≤x-s) (lo : x+s≤C) :
      evol v s x=evol seedRow s x := light _ _ _ _ (fun _ a b=>same _ (by omega) (by omega))
  have diff (s : Nat) (x : Int) (a : -(C:Int)≤x-(s+P:Nat)) (b : x+(s+P:Nat)≤C) :
      delta v P s x=delta seedRow P s x := by
    simp only [delta,local_ _ _ a b,local_ s x (by omega) (by omega)]
  have init : seedRow 1=true := by
    have rel := congrArg Prod.snd (backward 1)
    change (pair 0).2=(pair 1).1 at rel
    change (pair 1).1.getLsbD 0=true
    rw [←rel]; decide +kernel
  refine ⟨v,⟨C,fun _ h=>ite_eq_right (by omega)⟩,?_,?_,?_⟩
  · rw [same 0 (by omega) (by omega)]; decide +kernel
  · rw [same 1 (by dsimp [C]; omega) (by dsimp [C]; omega),init]
  intro t ht
  have z (s : Nat) (hs : s≤H+4) : delta v P s 0=false := by
    rw [diff s 0 (by dsimp [C]; omega) (by dsimp [C]; omega)]
    exact (signature m s).1
  apply assemble v P t (z t (by omega)) (z (t+2) (by omega)) (z (t+4) (by omega))
  rw [diff (t+2) (-2) (by dsimp [C]; omega) (by dsimp [C]; omega),
    diff (t+2) 2 (by dsimp [C]; omega) (by dsimp [C]; omega)]
  exact (signature m (t+2)).2

end Rule30Submission.OverlapOrbit
