import Ruliology.CellularAutomata.Rule30Diagonals

namespace Rule30Submission.CheckerboardRay

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals

/-- After a hold or either gain the left endpoint of the tested interval advances
by one. This includes a branch tested at a width below the actual maximum. -/
theorem left_endpoint (r parent : Int) (w v stride : Nat)
    (sites : r = parent + stride) (lengths : w+1 = v+stride) :
    r - (w : Int) + 1 = (parent - (v : Int) + 1) + 1 := by omega

private theorem returns (j m : Nat) : R j (m * 2^j) = R j 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, R_periodic, ih]

private theorem starts_white (j : Nat) (pos : 0<j) : R j 0 = false := by
  change decide (0 - (j : Int) = 0) = false
  exact decide_eq_false (by omega)

/-- Two neighboring covered sites on one moving left boundary become white together
at every indicated dyadic return. The starting row is the exact centered singleton. -/
theorem ray_reset (j m : Nat) :
    let t := m * 2^(j+2)
    cell t ((t : Int) - ((j+2 : Nat) : Int)) = false ∧
    cell t ((t : Int) - ((j+2 : Nat) : Int) + 1) = false := by
  dsimp only
  constructor
  · exact (returns (j+2) m).trans (starts_white _ (by omega))
  · let t := m * 2^(j+2)
    rw [show (t : Int) - ((j+2 : Nat) : Int) + 1 = (t : Int) - ((j+1 : Nat) : Int) by omega]
    change R (j+1) (m * 2^(j+2)) = false
    rw [show m * 2^(j+2) = (m*2) * 2^(j+1) by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2^_) 2]]
    exact (returns (j+1) (m*2)).trans (starts_white _ (by omega))

/-- The next common white pair on this ray has a finite deadline after every age. -/
theorem interruption (j A : Nat) :
    ∃ t : Nat, A < t ∧ t ≤ A + 2^(j+2) ∧
      cell t ((t : Int) - ((j+2 : Nat) : Int)) =
        cell t ((t : Int) - ((j+2 : Nat) : Int) + 1) := by
  let p := 2^(j+2)
  have positive : 0<p := Nat.pow_pos (by decide)
  have rem := Nat.mod_lt A positive
  have total := Nat.mod_add_div A p
  rw [Nat.mul_comm p (A/p)] at total
  let m := A/p+1
  have nextReturn : m*p = (A/p)*p + p := Nat.succ_mul _ _
  obtain ⟨h1,h2⟩ := ray_reset j m
  exact ⟨m*p, by omega, by change m*p ≤ A+p; omega, h1.trans h2.symm⟩

/-- An isolated copy at the right edge cannot be transported to a western observer
by whole-cone agreement. As soon as +A enters that observer's cone, -A is in it too. -/
theorem no_right_seed_copy (A s : Nat) (r : Int) (positive : 0 < A) (west : r ≤ 0)
    (reaches : (A : Int) ≤ r+s) :
    ∃ p : Int, r-s ≤ p ∧ p ≤ r+s ∧ cell A p ≠ decide (p = (A : Int)) := by
  refine ⟨-(A : Int), by omega, by omega, ?_⟩
  rw [cell_left_edge, decide_eq_false (show -(A : Int) ≠ (A : Int) by omega)]
  decide

end Rule30Submission.CheckerboardRay
