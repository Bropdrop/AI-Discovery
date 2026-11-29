import EastFold
import Ruliology.CellularAutomata.Rule30Window
namespace Rule30Submission.WestShort
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.EastFold

-- Recheck the stored age-274 western strip and one new age, 282.
private def bits (t : Nat) := Rule30Window.row t t % 2^19
private theorem bit_eq (t j : Nat) (hj : j≤18) : (bits t).testBit j=D j t := by
  simp only [bits,Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<19),Bool.true_and,
    Rule30Window.row_testBit t t (Nat.le_refl _),D]
private theorem initial : bits 274=bits 282 := by decide +kernel
private theorem next (u : Nat) : ∀ j≤18,D j (274+u)=D j (282+u) := by
  induction u with
  | zero => intro j hj; rw [Nat.add_zero,Nat.add_zero,←bit_eq _ _ hj,←bit_eq _ _ hj,initial]
  | succ u ih =>
    intro j hj
    cases j with
    | zero => simp [D_zero]
    | succ j =>
      cases j with
      | zero =>
        change D 1 ((274+u)+1)=D 1 ((282+u)+1)
        rw [D_one,D_one]
      | succ j =>
        change D (j+2) ((274+u)+1)=D (j+2) ((282+u)+1)
        rw [D_step,D_step,ih j (by omega),ih (j+1) (by omega),ih (j+2) hj]

theorem shift (j t : Nat) (hj : j≤18) (ht : 274≤t) : D j (t+8)=D j t := by
  convert (next (t-274) j hj).symm using 2 <;> omega

theorem shift_mul (m j t : Nat) (hj : j≤18) (ht : 274≤t) : D j (t+8*m)=D j t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show t+8*(m+1)=(t+8*m)+8 by omega,shift _ _ hj (by omega),ih]

private theorem early (k s : Nat) :
    eastern (19+k) (18+s) =
      if k≤17+2*s then D (17+2*s-k) (18+s) && D (17+2*s-k+1) (18+s) else false := by
  simpa using fold k s 0 (dvd_zero _)

theorem early_mul (m k s : Nat) (cap : 2*s≤k) (large : 528≤k) :
    eastern (19+(k+16*m)) (18+(s+8*m))=eastern (19+k) (18+s) := by
  rw [early,early]
  by_cases on : k≤17+2*s
  · simp only [ite_eq_left on,ite_eq_left (by omega : k+16*m≤17+2*(s+8*m)),
      show 17+2*(s+8*m)-(k+16*m)=17+2*s-k by omega,
      show 18+(s+8*m)=(18+s)+8*m by omega,shift_mul m _ (18+s) (by omega : 17+2*s-k≤18) (by omega),
      shift_mul m _ (18+s) (by omega : 17+2*s-k+1≤18) (by omega)]
  · rw [ite_eq_right on,ite_eq_right (by omega : ¬k+16*m≤17+2*(s+8*m))]

theorem early_word (k s : Nat) (cap : 2*s≤k) (large : 528≤k) :
    eastern (19+(k+64)) (18+(s+32))=eastern (19+k) (18+s) :=
  early_mul 4 k s cap large

theorem early_vanish (k s : Nat) (low : s<32) (large : 528≤k) :
    eastern (19+(k+64)) (18+s)=false := by
  rw [early,ite_eq_right (by omega)]

end Rule30Submission.WestShort
