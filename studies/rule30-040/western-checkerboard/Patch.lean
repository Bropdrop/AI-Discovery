import Ruliology.CellularAutomata.Rule30BlackRunErosion
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

namespace Rule30Submission.WesternCheckerboard

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize Rule30Realization
open Rule30BlackRunErosion (alt alt_pred)

/-- A spatial interval with all even sites black and all odd sites white. -/
def Patch (x : Int → Bool) (t : Nat) (lo hi : Int) : Prop :=
  ∀ p : Int, lo ≤ p → p ≤ hi → evol x t p = alt p

private theorem alt_succ (p : Int) : alt (p + 1) = !alt p := by
  have pred := alt_pred (p + 1)
  rw [show p + 1 - 1 = p by omega] at pred
  rw [pred, Bool.not_not]

private theorem alt_two (p : Int) : alt (p + 2) = alt p := by
  rw [show p + 2 = (p + 1) + 1 by omega, alt_succ, alt_succ, Bool.not_not]

private theorem erode_one {x : Int → Bool} {t : Nat} {lo hi : Int}
    (h : Patch x t lo hi) (edge : alt hi = true) : Patch x (t + 1) (lo + 1) hi := by
  intro p left right
  change rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) = alt p
  rw [h (p - 1) (by omega) (by omega), h p (by omega) right, alt_pred]
  by_cases atEdge : p = hi
  · subst p
    rw [edge]
    rfl
  · rw [h (p + 1) (by omega) (by omega), alt_succ]
    cases alt p <;> rfl

private theorem erode {x : Int → Bool} {t : Nat} {lo hi : Int}
    (h : Patch x t lo hi) (edge : alt hi = true) (n : Nat) :
    Patch x (t + n) (lo + (n : Int)) hi := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show lo + ((n+1 : Nat) : Int) = (lo + (n : Int)) + 1 by omega]
    exact erode_one ih edge

private theorem gain_two {x : Int → Bool} {t : Nat} {lo hi : Int}
    (h : Patch x t lo hi) (edge : alt hi = true) (room : lo + 8 ≤ hi) :
    Patch x (t + 9) (lo + 9) (hi + 2) := by
  have nine := Rule30FiniteBlackRuns.nine_black x t hi (fun s hs =>
    (erode h edge s hi (by omega) (by omega)).trans edge)
  intro p left right
  by_cases old : p ≤ hi
  · exact erode h edge 9 p (by omega) old
  · by_cases first : p = hi + 1
    · subst p
      rw [alt_succ, edge]
      exact nine.1
    · have second : p = hi + 2 := by omega
      subst p
      rw [alt_two, edge]
      exact nine.2

/-- Each nine-tick advance adds two eastern sites and costs seven units of interval span. -/
theorem advance {x : Int → Bool} (k t : Nat) (lo hi : Int) (h : Patch x t lo hi)
    (edge : alt hi = true) (room : lo + 7 * (k : Int) + 1 ≤ hi) :
    Patch x (t + 9 * k) (lo + 9 * (k : Int)) (hi + 2 * (k : Int)) := by
  induction k generalizing t lo hi with
  | zero => simpa using h
  | succ k ih =>
    have next := gain_two h edge (by omega)
    have nextEdge : alt (hi + 2) = true := (alt_two hi).trans edge
    have more := ih (t+9) (lo+9) (hi+2) next nextEdge (by omega)
    rw [show t + 9 * (k+1) = t+9+9*k by omega,
        show lo + 9 * ((k+1 : Nat) : Int) = lo+9+9*(k : Int) by omega,
        show hi + 2 * ((k+1 : Nat) : Int) = hi+2+2*(k : Int) by omega]
    exact more

/-- No assumption on either exterior. A checkerboard west of zero forces a center run. -/
theorem reach_center (x : Int → Bool) (a k L : Nat) (positive : 0 < L)
    (h : Patch x a (-(9 * (k : Int) + L)) (-(2 * (k : Int)))) :
    ∀ n : Nat, n ≤ L → evol x (a + 9 * k + n) 0 = true := by
  have evenEnd : alt (-(2 * (k : Int))) = true := by
    apply decide_eq_true
    omega
  have advanced := advance k a _ _ h evenEnd (by omega)
  have centerPatch : Patch x (a + 9 * k) (-(L : Int)) 0 := by
    rw [show -(9 * (k : Int) + L) + 9 * (k : Int) = -(L : Int) by omega,
        show -(2 * (k : Int)) + 2 * (k : Int) = 0 by omega] at advanced
    exact advanced
  intro n hn
  exact (erode centerPatch (by decide) n 0 (by omega) (by omega)).trans (by decide)

/-- A P-tick black run gives an actual lag-P discrepancy with an explicit deadline. -/
theorem lag_witness (a P : Nat) (hp : 0 < P)
    (black : ∀ s : Nat, s < P → center (a+s) = true) :
    ∃ t, a ≤ t ∧ t ≤ 2*a + P ∧ center (t+P) ≠ center t := by
  obtain ⟨w, start, finish, white⟩ := Rule30CenterRuns.exists_white (a+P) (by omega)
  apply Classical.byContradiction
  intro noWitness
  have agrees (t : Nat) (lower : a ≤ t) (upper : t ≤ 2*a+P) : center (t+P) = center t := by
    apply Classical.byContradiction
    intro different
    exact noWitness ⟨t, lower, upper, different⟩
  have throughWhite (j : Nat) : a+j ≤ w → center (a+j) = true := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro limit
      by_cases small : j < P
      · exact black j small
      · have earlier := ih (j-P) (by omega) (by omega)
        have same := agrees (a+(j-P)) (by omega) (by omega)
        rw [show a+j = a+(j-P)+P by omega, same]
        exact earlier
  have last := throughWhite (w-a) (by omega)
  rw [show a+(w-a) = w by omega, white] at last
  contradiction

/-- Sufficient spatial occurrence hypothesis for the official singleton prize proposition. -/
theorem problem1_of_patches
    (patches : ∀ L : Nat, 0 < L → ∃ a k : Nat, 0 < k ∧
      Patch seed a (-(9 * (k : Int) + L)) (-(2 * (k : Int)))) : Problem1 := by
  intro ⟨T, P, hp, periodic⟩
  obtain ⟨a, k, _, h⟩ := patches (T+P) (by omega)
  have run := reach_center seed a k (T+P) (by omega) h
  have black (s : Nat) (hs : s < P) : center (a+9*k+T+s) = true := by
    have tick := run (T+s) (by omega)
    rw [evol_seed] at tick
    rw [Nat.add_assoc (a+9*k) T s]
    exact tick
  obtain ⟨t, lower, _, different⟩ := lag_witness (a+9*k+T) P hp black
  exact different (periodic t (by omega))

end Rule30Submission.WesternCheckerboard
