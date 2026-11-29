import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# A finite western-only certificate for a black birth cell

This is a conditional certificate. It does not establish that the zero-boundary
test eventually fails for every genuine singleton launch row.
-/

namespace Rule30Submission.WesternBirth

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize Rule30Realization Rule30ZeroBoundary
open Rule30PeriodTwoCoupled Rule30PeriodTwoSideways Rule30ZeroBoundaryBarriers

/-- A white result in the even-time ZBL test forces a black birth cell beyond
the singleton collar in every configuration that extends that collar and has
an alternating center from age `S`. No gate repetition is assumed. -/
theorem black_birth_of_western_failure (x : Int → Bool) (S n : Nat)
    (collar : ∀ p : Int, -(S : Int) ≤ p → x p = seed p)
    (alternating : ∀ t, evol x (S+t) 0 = altCol t)
    (failure : zrow (leftRow S) (2*n) 1 = false) :
    ∃ d : Nat, S < d ∧ d ≤ S+2*n+1 ∧ x (-(d : Int)) = true := by
  apply Classical.byContradiction
  intro absent
  have whites (d : Nat) (lo : S < d) (hi : d ≤ S+2*n+1) :
      x (-(d : Int)) = false := by
    cases h : x (-(d : Int)) with
    | false => rfl
    | true => exact False.elim (absent ⟨d, lo, hi, h⟩)
  have expanded (p : Int) (hp : -((S+2*n+1 : Nat) : Int) ≤ p) :
      x p = seed p := by
    by_cases near : -(S : Int) ≤ p
    · exact collar p near
    · have neg : p < 0 := by omega
      have identity : p = -(((-p).toNat : Nat) : Int) := by omega
      rw [identity, whites (-p).toNat (by omega) (by omega)]
      simp [seed]
      omega
  have row_agree (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 1+2*n) :
      evol x S (-(k : Int)) = leftRow S k := by
    have h := evol_local_ge (x := seed) (x' := x) (d := 0)
      (a := -((S+2*n+1 : Nat) : Int))
      (fun p hp => by simpa using expanded p hp) S (-(k : Int)) (by omega)
    simpa only [Int.add_zero, evol_seed, leftRow] using h
  have hx : ∀ t, evol (evol x S) t 0 = altCol t := by
    intro t
    rw [evol_restart]
    exact alternating t
  have black := left_inX (evol x S) hx n
  have same := zrow_light_cone (L := fun k => evol x S (-(k : Int)))
    (L' := leftRow S) (2*n) 1 row_agree
  rw [same, failure] at black
  contradiction

/-- A prescribed center with the genuine prefix through `S` reconstructs the
singleton collar through original western depth `S`. -/
theorem reconstructed_collar (c : Nat → Bool) (S : Nat)
    (prelude : ∀ t, t ≤ S → c t = center t) :
    ∀ p : Int, -(S : Int) ≤ p → conf seed c p = seed p := by
  have original : conf seed center = seed := by
    apply unique (realize seed center).1
    intro t
    rw [(realize seed center).2, evol_seed]
    rfl
  intro p hp
  by_cases right : 1 ≤ p
  · exact (realize seed c).1 p right
  · have same := lc_congr seed (-p).toNat 0 (fun t ht => prelude t (by omega))
    have h : conf seed c p = conf seed center p := by
      simpa only [conf, ite_eq_right right] using same
    simpa [original] using h

/-- The certificate specialized to the exact birth reconstruction from the
genuine singleton center history and the originally white eastern ray. -/
theorem reconstructed_black_of_western_failure (c : Nat → Bool) (S n : Nat)
    (prelude : ∀ t, t ≤ S → c t = center t)
    (alternating : ∀ t, c (S+t) = altCol t)
    (failure : zrow (leftRow S) (2*n) 1 = false) :
    ∃ d : Nat, S < d ∧ d ≤ S+2*n+1 ∧ conf seed c (-(d : Int)) = true := by
  apply black_birth_of_western_failure (conf seed c) S n
    (reconstructed_collar c S prelude) _ failure
  intro t
  rw [(realize seed c).2, alternating]

/-- The exact remaining western-only obligation for singleton launch rows. -/
def SingletonWestEscapes : Prop :=
  ∀ S, center S = true → ∃ n, zrow (leftRow S) (2*n) 1 = false

/-- The universal western-only obligation would exclude every alternating
singleton tail, including arbitrary transients. -/
theorem no_alternating_tail_of_singleton_west_escapes
    (escape : SingletonWestEscapes) :
    ¬ ∃ S, ∀ t, center (S+t) = altCol t := by
  rintro ⟨S, alt⟩
  have black : center S = true := by simpa [altCol] using alt 0
  obtain ⟨n, failure⟩ := escape S black
  obtain ⟨d, lo, _, contradiction⟩ := black_birth_of_western_failure seed S n
    (fun _ _ => rfl) (by simpa [evol_seed, center] using alt) failure
  have : d = 0 := by simpa [seed] using contradiction
  omega

end Rule30Submission.WesternBirth
