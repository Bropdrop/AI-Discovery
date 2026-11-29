import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.InteriorControl
open Ruliology.CellularAutomata Rule30Jen Rule30Window

/-- An interior balanced fork in the genuine singleton. At launches 9 and 16
both first discrepancies are at depth 2, and centers agree through tick 2,
although the absolute index of the incoming ray is 10, or 2 modulo 8. -/
theorem rows :
    (∀j : Fin 5, cell 9 (j.val-2 : Int) = ([false,true,true,false,false] : List Bool)[j.val]'(by simp) ∧
                 cell 16 (j.val-2 : Int) = ([true,true,true,false,true] : List Bool)[j.val]'(by simp)) ∧
    (∀s : Fin 3, cell (9+s.val) 0=cell (16+s.val) 0) := by
  have bit (t : Nat) (x : Int) (h : t≤20) (lo : -20≤x) :
      cell t x = (row 20 t).testBit (x+20).toNat := by
    rw [row_testBit 20 t h,Int.toNat_of_nonneg (by omega)];simp
  constructor
  · intro j
    rw [bit 9 _ (by decide) (by omega),bit 16 _ (by decide) (by omega)]
    revert j; decide +kernel
  · intro s
    rw [bit (9+s.val) _ (by omega) (by decide),bit (16+s.val) _ (by omega) (by decide)]
    revert s; decide +kernel

#print axioms rows
end Rule30Submission.InteriorControl
