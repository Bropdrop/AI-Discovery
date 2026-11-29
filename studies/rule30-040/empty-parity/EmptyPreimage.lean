import ReturnFront
import Ruliology.CellularAutomata.Rule30Diagonals

namespace Rule30Submission.EmptyReturnPreimage
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EmptyReturnFront

/-- The first n eastern sites are white. -/
def Empty (x : Row) (n : Nat) := ∀ j : Nat, j < n → x ((j:Int)+1) = false

private theorem zero_equations (x : Row) (n : Nat) :
    Empty (evol x 1) n ↔ ∀ j : Nat, j < n →
      x (j:Int) = (x ((j:Int)+1) || x ((j:Int)+2)) := by
  unfold Empty
  have zero (a b c : Bool) : rule a b c = false ↔ a = (b || c) := by decide +revert
  simp only [evol, show ∀ j : Int, j+1-1=j by intro; omega,
    show ∀ j : Int, j+1+1=j+2 by intro; omega,zero]

private theorem adjacent (a b c d : Bool) (h : a = (b || c)) (i : b = (c || d)) :
    a = b := by revert h i; decide +revert

private theorem ancestors (x : Row) (n : Nat) (h : Empty (evol x 1) (n+1)) :
    (∀ j : Nat, j ≤ n → x (j:Int) = x 0) ∧
    (x ((n:Int)+1) || x ((n:Int)+2)) = x 0 := by
  have eqs := (zero_equations x _).1 h
  have sameBits (j : Nat) (bound : j ≤ n) : x (j:Int) = x 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have a := eqs j (by omega)
      have b := eqs (j+1) (by omega)
      rw [Nat.cast_add_one,show (j:Int)+1+1=(j:Int)+2 by omega] at b
      exact (adjacent _ _ _ _ a b).symm.trans (ih (by omega))
  exact ⟨sameBits,(eqs n (by omega)).symm.trans (sameBits n (by omega))⟩

private theorem white_step (x : Row) (n : Nat) (white : x 0 = false) :
    Empty (evol x 1) (n+1) ↔ Empty x (n+2) := by
  constructor
  · intro h
    obtain ⟨pre,last⟩ := ancestors x n h
    rw [white,Bool.or_eq_false_iff] at last
    intro j hj
    by_cases lt : j < n
    · exact (pre (j+1) (by omega)).trans white
    · by_cases eq : j = n
      · subst j; exact last.1
      · have pos : (j:Int)+1=(n:Int)+2 := by omega
        simpa only [pos] using last.2
  · intro h
    apply (zero_equations x _).2
    intro j hj
    have atPos (i : Nat) (bound : i ≤ n+2) : x (i:Int) = false := by
      cases i with
      | zero => exact white
      | succ i => exact h i (by omega)
    rw [atPos j (by omega), ← Nat.cast_add_one, atPos (j+1) (by omega),
        show (j:Int)+2=((j+2:Nat):Int) by omega,atPos (j+2) (by omega)]
    rfl

private theorem black_step (x : Row) (n : Nat) (black : x 0 = true) :
    Empty (evol x 1) (n+1) ↔ (∀ j : Nat, j ≤ n → x (j:Int) = true) ∧
      (x ((n:Int)+1) || x ((n:Int)+2)) = true := by
  constructor
  · intro h
    simpa only [black] using ancestors x n h
  · rintro ⟨pre,last⟩
    apply (zero_equations x _).2
    intro j hj
    rw [pre j (by omega)]
    by_cases jn : j=n
    · subst j; exact last.symm
    · rw [← Nat.cast_add_one,pre (j+1) (by omega),Bool.true_or]

/-- Peeling a complete white time interval grows the right zero prefix by one site per tick. -/
private theorem peel (x : Row) (t k : Nat)
    (whites : ∀ j < k, evol x (t+j) 0 = false) (n : Nat) :
    Empty (evol x (t+k)) (n+1) ↔ Empty (evol x t) (n+k+1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := white_step (evol x (t+k)) n (whites k (by omega))
    change Empty (evol x (t+k+1)) (n+1) ↔ _ at h
    rw [show t+(k+1)=t+k+1 by omega,h]
    have prior := ih (fun j hj => whites j (by omega)) (n+1)
    rw [show n+1+k+1 = n+(k+1)+1 by omega] at prior
    exact prior

/-- Let k be the number of intervening white center ticks since a black launch.
An eastern 00 at the return has an exact spatial test on that older row. -/
theorem empty_return_iff (x : Row) (k : Nat) (black : x 0 = true)
    (whites : ∀ j < k, evol x (j+1) 0 = false) :
    Empty (evol x (k+1)) 2 ↔ (∀ j : Nat, j ≤ k+1 → x (j:Int) = true) ∧
      (x ((k:Int)+2) || x ((k:Int)+3)) = true := by
  have h := peel x 1 k (fun j hj => by simpa [Nat.add_comm] using whites j hj) 1
  rw [show 1+k=k+1 by omega] at h
  apply h.trans
  have b := black_step x (k+1) black
  rw [Nat.cast_add_one, show (k:Int)+1+1=(k:Int)+2 by omega,show (k:Int)+1+2=(k:Int)+3 by omega] at b
  exact b

/-- The single-seed light cone gives a quantitative bound on the age of
the previous black launch whenever an eastern 00 is seen at the return. -/
theorem singleton_age_bound (A k : Nat) (black : cell A 0 = true)
    (whites : ∀ j < k, cell (A+(j+1)) 0 = false)
    (empty : Empty (cell (A+(k+1))) 2) : k+2 ≤ A := by
  have h := empty_return_iff (cell A) k black (fun j hj => by rw [restart]; exact whites j hj)
  have actual : Empty (evol (cell A) (k+1)) 2 := by simpa only [Empty,restart] using empty
  have last := (h.mp actual).2
  by_contra! small
  rw [Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega),
      Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)] at last
  contradiction

end Rule30Submission.EmptyReturnPreimage
