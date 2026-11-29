import Ancestry

namespace Rule30Submission.AncestryBudget
open Ruliology.CellularAutomata Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift Rule30Submission.CounterProbe Rule30Submission.Ancestry

/-- Quantitative lower bound: each extra 2A of white padding forces a distinct
    initial black cell, in addition to the ancestor of the observed western bit. -/
theorem budget (v : Row) (A d R k : Nat) (sparse : Sparse v A d R) (narrow : d≤A)
    (pad : d+2*A*k≤R) : ∃ f : Fin (k+1) → Int, Function.Injective f ∧ ∀ i, v (f i)=true := by
  classical
  obtain ⟨z,lz,rz,bz⟩ := ancestor v A d sparse.1
  let rad (n : Nat) := d+A+2*A*n
  have sample (n : Nat) (hn : n<k) :
      ∃ x : Int, (rad n:Int) < |x| ∧ |x|≤(rad (n+1):Int) ∧ v x=true := by
    have step := Nat.mul_le_mul_left (2*A) (by omega : n+1≤k)
    rw [Nat.mul_succ] at step
    have succ : (rad (n+1):Int)=(rad n:Int)+2*A := by simp [rad,Nat.mul_succ,add_assoc]
    rcases guard_pair v A d R (rad n) (rad n) sparse narrow (by dsimp [rad]; omega) (by dsimp [rad]; omega)
        (by dsimp [rad]; omega) (by dsimp [rad]; omega) with h|h
    · obtain ⟨x,l,r,b⟩ := h
      refine ⟨x,?_,?_,b⟩ <;> rw [abs_of_neg (by omega : x<0)] <;> omega
    · obtain ⟨x,l,r,b⟩ := h
      refine ⟨x,?_,?_,b⟩ <;> rw [abs_of_nonneg (by omega : 0≤x)] <;> omega
  let f (i : Fin (k+1)) : Int := if h : i.val=0 then z else (sample (i.val-1) (by omega)).choose
  have monotone (n m : Nat) (h : n≤m) : rad n≤rad m :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have ordered (i j : Fin (k+1)) (h : i<j) : |f i| < |f j| := by
    have jpos : j.val≠0 := by omega
    have upper := (sample (j.val-1) (by omega)).choose_spec.1
    dsimp [f]
    rw [dite_eq_right jpos]
    split
    · have base : |z|≤((rad 0:Nat):Int) := by
        rw [abs_le]; dsimp [rad]; omega
      have lift := monotone 0 (j.val-1) (by omega)
      omega
    · have lower := (sample (i.val-1) (by omega)).choose_spec.2.1
      have lift := monotone (i.val-1+1) (j.val-1) (by omega)
      omega
  refine ⟨f,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · have no := ordered i j h; rw [eq] at no; omega
    · exact h
    · have no := ordered j i h; rw [eq] at no; omega
  · intro i
    dsimp [f]
    split
    · exact bz
    · exact (sample (i.val-1) (by omega)).choose_spec.2.2

theorem packet_sparse (v : Row) (w A R : Nat) (a b : Bool) (room : w+1≤R) (pos : 0<w)
    (agree : ∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=packet w a b x) :
    Sparse v A (w+1) R := by
  constructor
  · rw [agree _ (by omega) (by omega)]
    exact ite_eq_left (by omega)
  · intro x l r black
    rw [agree x l r] at black
    by_contra! bad
    simp [packet,show x≠ -(w:Int)-1 by omega,show x≠ -(w:Int) by omega,show x≠(w:Int) by omega] at black

/-- The four 028 probe profiles admit finite ancestors for arbitrarily large
    padding, and every such ancestor satisfies the quantitative budget lower bound. -/
theorem padded (w A k : Nat) (pos : 0<w) (narrow : w+1≤A) (a b : Bool) :
    let R:=w+1+2*A*k
    (∃ v : Row, Bounded v ∧ ∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=packet w a b x) ∧
    ∀ v : Row, (∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=packet w a b x) →
      ∃ f : Fin (k+1) → Int, Function.Injective f ∧ ∀ i, v (f i)=true := by
  exact ⟨patch _ _ _, fun v h => budget v A (w+1) _ k (packet_sparse _ _ _ _ _ _ (by omega) pos h) narrow (by omega)⟩

end Rule30Submission.AncestryBudget
