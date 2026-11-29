import ReservoirWord

namespace Rule30Submission.Reservoir150
open Rule30Submission SourceMemory Blocks ReservoirWord

private theorem join (f : Field) (a b : Nat) : run f (a+b)=run (run f a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L ih

-- The dyadic Rule 150 identity used in RULE30-018, here available on a free row.
private theorem jump (k : Nat) (f : Field) : run f (2^k)=skip (2^k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,Nat.mul_two,join,ih,ih]
    funext x
    simp only [skip,three,show x-((2^k:Nat):Int)-(2^k:Nat)=x-((2^k+2^k:Nat):Int) by omega,
      show x+((2^k:Nat):Int)+(2^k:Nat)=x+((2^k+2^k:Nat):Int) by omega,
      sub_add_cancel,add_sub_cancel_right,Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
    simp [Bool.xor_left_comm]

private theorem shape (k m : Nat) (far : 3*2^k<2^m) (i : Nat) (hi : i<2^k) :
    run (point 0) (2^k+2^m) ((i+1:Nat):Int)=decide (i+1=2^k) := by
  rw [join,jump,jump]
  let x : Int:=((i+1:Nat):Int)
  let a : Nat:=2^k
  let b : Nat:=2^m
  have apart : (3:Int)*a<b := by exact_mod_cast far
  have lo : 0<x := by dsimp [x]; omega
  have cap : x≤a := Int.ofNat_le.mpr (Nat.succ_le_of_lt hi)
  have outside (y : Int) (away : y< -(a:Int) ∨ (a:Int)<y) : skip a (point 0) y=false := by
    simp [skip,point,three,show y-(a:Int)≠0 by omega,show y≠0 by omega,show y+(a:Int)≠0 by omega]
  change three (skip a (point 0) (x-b)) (skip a (point 0) x) (skip a (point 0) (x+b))=_
  rw [outside (x-b) (Or.inl (by omega)),outside (x+b) (Or.inr (by omega))]
  by_cases e : i+1=2^k
  · have z : x=a := congrArg Int.ofNat e
    simp [three,skip,point,z,e,show a≠0 by exact Nat.ne_of_gt (Nat.two_pow_pos k),show (a:Int)+a≠0 by omega]
  · have z : x≠a := fun h=>e (Int.ofNat_inj.mp h)
    simp [three,skip,point,e,show x-(a:Int)≠0 by omega,show x≠0 by omega,show x+(a:Int)≠0 by omega]

/-- Finite singleton ancestry, a constant center, and arbitrarily late
    spatial windows with no short period all coexist in the linear control. -/
theorem control : (∀ t,run (point 0) t 0=true) ∧
    ∀ k N : Nat, ∃ t≥N,∀ p,0<p → p<2^k →
      ¬Fits (fun i=>run (point 0) t ((i+1:Nat):Int)) (2^k) p := by
  constructor
  · intro t
    have symm : mirror (point 0) := by intro x; simp [point]
    rw [mirror_center _ symm]; rfl
  · intro k N
    let a:=2^k
    let m:=N+3*a+1
    have grow (h : Nat) : h<2^h := Nat.lt_two_pow_self
    have far : 3*a<2^m := by have:=grow m; dsimp [m] at *; omega
    refine ⟨a+2^m,by have:=grow m; dsimp [m] at *; omega,?_⟩
    intro p hp small fit
    let i:=a-1-p
    have room : i+p<a := by dsimp [i,a] at *; omega
    have eqn:=fit i room
    change run (point 0) (2^k+2^m) ((i+p+1:Nat):Int)=run (point 0) (2^k+2^m) ((i+1:Nat):Int) at eqn
    rw [shape k m far _ room,shape k m far i (by omega)] at eqn
    simp only [show i+p+1=2^k by dsimp [i,a]; omega,
      decide_true,decide_eq_false (show i+1≠2^k by dsimp [i,a]; omega)] at eqn
    contradiction

end Rule30Submission.Reservoir150
