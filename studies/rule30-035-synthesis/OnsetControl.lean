import R034

namespace Rule30Submission.OnsetControl

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30Realization

/-- The fixed finite seeds {0} and {0,1}, at every even observer x,
can differ only at time x−1, and do so whenever x is positive. This is a corollary of the official stripe-seed formula, entry 21. -/
theorem isolated (x t : Nat) (even : x%2=0) :
    (evol (AncestralComb.seed 1) t (x:Int) ≠ cell t (x:Int)) ↔ t+1=x := by
  rw [AncestralComb.exact 1 (by decide),AncestralComb.film]
  rcases lt_trichotomy x t with lt|eq|gt
  · simp only [ite_eq_left (show (x:Int)<(t:Int) by omega),ne_self_iff_false,
      false_iff]; omega
  · subst t
    have edge : cell x (x:Int)=true := by simpa [R] using R_zero x
    have e : (x:Int)%2=0 := by omega
    simp [AncestralComb.evenSite,e,edge]
  · rw [cell_eq_false_of_gt t _ (by omega)]
    simp [show ¬(x:Int)<t by omega,show ¬(x:Int)<(t:Int)+1 by omega,
      show (x:Int)=(t:Int)+1 ↔ t+1=x by omega]

/-- Restarting the same two genuine evolutions places the lone difference
at an arbitrary prescribed elapsed age, with all previous and subsequent
readings equal. Each observer is fixed throughout the comparison. -/
theorem prescribed (n : Nat) :
    ∀ t : Nat, (evol (AncestralComb.seed 1) (n+1+t) ((2*n+2:Nat):Int) ≠
      cell (n+1+t) ((2*n+2:Nat):Int)) ↔ t=n := by
  intro t
  rw [isolated _ _ (by omega)]
  omega

end Rule30Submission.OnsetControl
