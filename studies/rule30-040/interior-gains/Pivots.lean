import Ruliology.CellularAutomata.Rule30LightCone

namespace Rule30Submission.InteriorPivots

open Ruliology.CellularAutomata Rule30Realization Rule30LightCone

/-- An observation at an arbitrary age with leftmost initial ancestor p. -/
def observe (x : Int → Bool) (age : Int → Nat) (p : Int) : Bool :=
  evol x (age p) (p + (age p : Int))

private theorem agree {x y : Int → Bool} (age : Int → Nat) (p : Int)
    (east : ∀ q, p ≤ q → x q = y q) : observe x age p = observe y age p := by
  apply evol_window
  intro q lo _
  exact east q (by omega)

private theorem pivot {x y : Int → Bool} (age : Int → Nat) (p : Int)
    (east : ∀ q, p < q → x q = y q) (flip : x p = !y p) :
    observe x age p = !observe y age p := by
  apply evol_flip_leftmost
  · intro q lo _
    exact east q (by omega)
  · rwa [show p + (age p : Int) - (age p : Int) = p by omega]

/-- With the exterior birth cells fixed, one reading per distinct leftmost
ancestor in a consecutive interval can be prescribed independently and uniquely. -/
theorem unique_birth_word (base : Int → Bool) (age : Int → Nat) (wanted : Int → Bool)
    (r : Int) (n : Nat) :
    ∃ x : Int → Bool,
      (∀ p, p ≤ r - (n : Int) ∨ r < p → x p = base p) ∧
      (∀ p, r - (n : Int) < p → p ≤ r → observe x age p = wanted p) ∧
      ∀ y : Int → Bool,
        (∀ p, p ≤ r - (n : Int) ∨ r < p → y p = base p) →
        (∀ p, r - (n : Int) < p → p ≤ r → observe y age p = wanted p) → y = x := by
  have existsWord : ∀ k : Nat, ∃ x : Int → Bool,
      (∀ p, p ≤ r - (k : Int) ∨ r < p → x p = base p) ∧
      ∀ p, r - (k : Int) < p → p ≤ r → observe x age p = wanted p := by
    intro k
    induction k with
    | zero => exact ⟨base, fun _ _ => rfl, fun _ h₁ h₂ => by omega⟩
    | succ k ih =>
      obtain ⟨z, fixed, readings⟩ := ih
      let q := r - (k : Int)
      let x := fun p => if p = q then xor (z p) (xor (observe z age q) (wanted q)) else z p
      have rest : ∀ p, p ≠ q → x p = z p := by
        intro p h
        simp [x,h]
      have at_q : observe x age q = wanted q := by
        by_cases h : observe z age q = wanted q
        · have eqx : x = z := by funext p; simp [x,h]
          rw [eqx,h]
        · have neg : xor (observe z age q) (wanted q) = true := by
            cases e : observe z age q <;> cases f : wanted q <;> simp_all
          have unequal : (!(observe z age q)) = wanted q := by
            cases e : observe z age q <;> cases f : wanted q <;> simp_all
          exact (pivot age q (fun p hp => rest p (by omega)) (by simp [x,neg])).trans unequal
      refine ⟨x, ?_, ?_⟩
      · intro p outside
        rw [rest p (by dsimp [q]; omega)]
        exact fixed p (by omega)
      · intro p lo hi
        by_cases hp : p = q
        · simpa [hp] using at_q
        · have lt : q < p := by dsimp [q] at *; omega
          exact (agree age p (fun s hs => rest s (by omega))).trans (readings p lt hi)
  obtain ⟨x, fixed, readings⟩ := existsWord n
  refine ⟨x, fixed, readings, ?_⟩
  intro y fy ry
  have sweep : ∀ k : Nat, k ≤ n → ∀ p, r - (k : Int) < p → y p = x p := by
    intro k
    induction k with
    | zero =>
      intro _ p hp
      exact (fy p (Or.inr (by omega))).trans (fixed p (Or.inr (by omega))).symm
    | succ k ih =>
      intro bound p hp
      by_cases farther : r - (k : Int) < p
      · exact ih (by omega) p farther
      · have at_p : observe y age p = observe x age p :=
          (ry p (by omega) (by omega)).trans (readings p (by omega) (by omega)).symm
        by_cases same : y p = x p
        · exact same
        · have neg : y p = !x p := by cases e : y p <;> cases f : x p <;> simp_all
          have flip := pivot age p (fun s hs => ih (by omega) s (by omega)) neg
          rw [at_p] at flip
          have no_self (v : Bool) : v ≠ !v := by cases v <;> decide
          exact (no_self _ flip).elim
  funext p
  by_cases far : r - (n : Int) < p
  · exact sweep n (Nat.le_refl _) p far
  · exact (fy p (Or.inl (by omega))).trans (fixed p (Or.inl (by omega))).symm

/-- Observation age for the terminal and the three newly read bits on each earlier tick. -/
private def gateAge (a : Nat) (b p : Int) : Nat :=
  if b - (a : Int) ≤ p then a else a - (b - (a : Int) - p + 2).toNat / 3

/-- Fix every initial cell outside the stated interval to its genuine singleton value.
Inside, any prescription for the ten terminal readings and every earlier triple is realizable. -/
theorem gate_history_controls (a h : Nat) (hh : h ≤ a) (b : Int) (wanted : Int → Bool) :
    ∃ x : Int → Bool,
      (∀ p, p < b - (a : Int) - 3*(h : Int) ∨ b - (a : Int) + 9 < p → x p = seed p) ∧
      (∀ k : Int, 0 ≤ k → k < 10 →
        evol x a (b+k) = wanted (b-(a : Int)+k)) ∧
      ∀ j : Nat, 1 ≤ j → j ≤ h → ∀ k : Int, 0 ≤ k → k < 3 →
        evol x (a-j) (b-4*(j : Int)+k) = wanted (b-(a : Int)-3*(j : Int)+k) := by
  obtain ⟨x, fixed, readings, _⟩ :=
    unique_birth_word seed (gateAge a b) wanted (b-(a : Int)+9) (10+3*h)
  refine ⟨x, fun p out => fixed p (by omega), ?_, ?_⟩
  · intro k lo hi
    have e := readings (b-(a : Int)+k) (by omega) (by omega)
    have time : gateAge a b (b-(a : Int)+k) = a := ite_eq_left (by omega)
    unfold observe at e
    rwa [time, show b-(a : Int)+k+(a : Int)=b+k by omega] at e
  · intro j jpos jmax k lo hi
    let p := b-(a : Int)-3*(j : Int)+k
    have e := readings p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have time : gateAge a b p = a-j := by
      unfold gateAge
      rw [ite_eq_right (by dsimp [p]; omega)]
      have d : (b-(a : Int)-p+2).toNat/3=j := by dsimp [p]; omega
      rw [d]
    unfold observe at e
    rwa [time, show p+((a-j : Nat) : Int)=b-4*(j : Int)+k by dsimp [p]; omega] at e

private theorem center_recovers_window {x y : Int → Bool} (r : Int) (hr : r ≤ 0) (n : Nat)
    (fixed : ∀ p, p ≤ r-(n : Int) ∨ r<p → x p = y p)
    (readings : ∀ p, r-(n : Int)<p → p≤r →
      evol x (-p).toNat 0 = evol y (-p).toNat 0) : x = y := by
  let age := fun p : Int => (-p).toNat
  obtain ⟨z, _, _, unique⟩ := unique_birth_word y age (observe y age) r n
  have eq_read : ∀ p, r-(n : Int)<p → p≤r → observe x age p = observe y age p := by
    intro p lo hi
    unfold observe age
    rw [show p+(((-p).toNat : Nat) : Int)=0 by omega]
    exact readings p lo hi
  exact (unique x fixed eq_read).trans (unique y (fun _ _ => rfl) (fun _ _ _ => rfl)).symm

/-- Change any one of the backwards gate triples for a terminal at −5. This uses only
three initial sites west of the origin. A change in the triple first becomes visible
at the fixed center within the indicated three-tick window. -/
theorem one_triple_detection (base : Int → Bool) (a j : Nat) (hj : j ≤ a)
    (wanted : Int → Bool) :
    ∃ x : Int → Bool,
      (∀ p, p < -5-(a : Int)-3*(j : Int) ∨ -3-(a : Int)-3*(j : Int) < p → x p = base p) ∧
      (∀ k : Int, 0 ≤ k → k < 3 →
        evol x (a-j) (-5-4*(j : Int)+k) = wanted k) ∧
      (∀ t : Nat, t ≤ a+3*j+2 → evol x t 0 = evol base t 0) ∧
      ((∃ k : Int, 0 ≤ k ∧ k < 3 ∧ evol base (a-j) (-5-4*(j : Int)+k) ≠ wanted k) →
        ∃ t : Nat, a+3*j+3 ≤ t ∧ t ≤ a+3*j+5 ∧ evol x t 0 ≠ evol base t 0) := by
  let l : Int := -5-(a : Int)-3*(j : Int)
  obtain ⟨x, fixed, readings, _⟩ := unique_birth_word base (fun _ => a-j)
    (fun p => wanted (p-l)) (l+2) 3
  have triple : ∀ k : Int, 0 ≤ k → k < 3 → evol x (a-j) (-5-4*(j : Int)+k) = wanted k := by
    intro k lo hi
    have e := readings (l+k) (by omega) (by omega)
    unfold observe at e
    rwa [show l+k+((a-j : Nat) : Int) = -5-4*(j : Int)+k by dsimp [l]; omega,
         show l+k-l=k by omega] at e
  refine ⟨x, fun p outside => fixed p (by dsimp [l]; omega), triple, ?_, ?_⟩
  · intro t ht
    apply evol_window
    intro p lo _
    exact fixed p (Or.inr (by dsimp [l]; omega))
  · rintro ⟨k, klo, khi, different⟩
    classical
    by_cases mismatch : ∃ t : Nat, a+3*j+3 ≤ t ∧ t ≤ a+3*j+5 ∧ evol x t 0 ≠ evol base t 0
    · exact mismatch
    · have same := center_recovers_window (l+2) (by dsimp [l]; omega) 3 fixed (by
        intro p lo hi
        apply Classical.byContradiction
        intro bad
        exact mismatch ⟨(-p).toNat, by dsimp [l] at *; omega, by dsimp [l] at *; omega, bad⟩)
      exact (different (same ▸ triple k klo khi)).elim

end Rule30Submission.InteriorPivots
