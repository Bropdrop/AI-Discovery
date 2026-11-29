import Ruliology.CellularAutomata.Rule30Window
import Ruliology.CellularAutomata.Rule30Diagonals

namespace Rule30Submission.Pivot
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals

-- Packed strip certificate and autonomous replay preserved from RULE30-007.
private def west19 (t : Nat) := Rule30Window.row t t % 2^19
private def east19 (t : Nat) := (Rule30Window.row t t >>> (2*t-18)) % 2^19

private theorem west19_bit (t j : Nat) (h : j≤18) : (west19 t).testBit j=D j t := by
  simp only [west19,Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<19),Bool.true_and,Rule30Window.row_testBit t t (Nat.le_refl _),D]

private theorem east19_bit (t j : Nat) (age : 18≤2*t) (h : j≤18) :
    (east19 t).testBit (18-j)=R j t := by
  simp only [east19,Nat.testBit_mod_two_pow,decide_eq_true (by omega : 18-j<19),
    Bool.true_and,Nat.testBit_shiftRight,Rule30Window.row_testBit t t (Nat.le_refl _),R]
  congr 1; omega

-- The bounded computation initializes a deterministic strip recurrence.
-- Its 19 cells evolve autonomously on each side at every subsequent time.
private theorem west274 : west19 274=342547 := by decide +kernel
private theorem west530 : west19 530=342547 := by decide +kernel
private theorem east274 : east19 274=315254 := by decide +kernel
private theorem east530 : east19 530=315254 := by decide +kernel

private theorem strips_repeat (u : Nat) : ∀ j≤18,
    D j (274+u)=D j (530+u) ∧ R j (274+u)=R j (530+u) := by
  induction u with
  | zero =>
    intro j hj
    constructor
    · rw [←west19_bit _ _ hj,←west19_bit _ _ hj,west274,west530]
    · rw [←east19_bit _ _ (by decide) hj,←east19_bit _ _ (by decide) hj,east274,east530]
  | succ u ih =>
    intro j hj
    cases j with
    | zero => simp [D_zero,R_zero]
    | succ j =>
      cases j with
      | zero =>
        change D 1 ((274+u)+1)=D 1 ((530+u)+1) ∧ R 1 ((274+u)+1)=R 1 ((530+u)+1)
        rw [D_one,D_one,R_one_succ,R_one_succ,(ih 1 (by omega)).2]
        exact ⟨rfl,rfl⟩
      | succ j =>
        change D (j+2) ((274+u)+1)=D (j+2) ((530+u)+1) ∧ R (j+2) ((274+u)+1)=R (j+2) ((530+u)+1)
        rw [D_step j (274+u),D_step j (530+u),R_step j (274+u),R_step j (530+u)]
        rw [(ih j (by omega)).1,(ih (j+1) (by omega)).1,(ih (j+2) hj).1,
            (ih j (by omega)).2,(ih (j+1) (by omega)).2,(ih (j+2) hj).2]
        exact ⟨rfl,rfl⟩

private theorem strips_phase (k : Nat) :
    D 18 (274+256*k)=true ∧ R 18 (274+256*k)=false := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,←west19_bit 274 18 (by decide),
        ←east19_bit 274 18 (by decide) (by decide),west274,east274]
    decide
  | succ k ih =>
    have step := strips_repeat (256*k) 18 (by decide)
    rw [show 274+256*(k+1)=530+256*k by omega,←step.1,←step.2]
    exact ih

theorem asymmetry (d : Nat) (hd : 256≤d) (multiple : 256∣d) :
    xor (cell (18+d) (-(d:Int))) (cell (18+d) (d:Int))=true := by
  obtain ⟨k, hk⟩ := multiple
  have eqn : 18+d=274+256*(k-1) := by omega
  have ⟨w,e⟩ := strips_phase (k-1)
  rw [←eqn] at w e
  unfold D at w
  unfold R at e
  rw [show ((18:Nat):Int)-((18+d:Nat):Int)= -(d:Int) by omega] at w
  rw [show ((18+d:Nat):Int)-((18:Nat):Int)=(d:Int) by omega] at e
  rw [w,e]; rfl

end Rule30Submission.Pivot
