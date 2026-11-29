import Ruliology.CellularAutomata.Rule30EtherFamilies
import Mathlib.Tactic

namespace Rule30Submission.EasternEther
open Ruliology.CellularAutomata Rule30Ether Rule30EtherFamilies Rule30PeriodTwoCoupled
  Rule30PeriodTwoSideways Rule30ZeroBoundary Rule30Realization

/-- Either prefix is read at an initial black tick of the alternating clock. The
first agrees with 11111 and then zeros through cell 28. The second agrees with
111101111 and then zeros through cell 24. Every subsequent cell is free. -/
def lockedPrefix (R : Nat → Bool) : Prop := AgreesPrefix 28 R R31 ∨ AgreesPrefix 24 R R495

private theorem kicks (R : Nat → Bool) (h : lockedPrefix R) (s : Nat) :
    u R s = (s % 2 == 1) := h.elim (fun h => u_prefix31 R h s) (fun h => u_prefix495 R h s)

/-- A black-start right half with these white-tick readings reconstructs the
phase-three ether throughout its western half. Its sole white residue is 2 modulo 7. -/
theorem support_of_kicks (R : Nat → Bool) (gate : ∀ s, u R s = (s % 2 == 1)) (k : Nat) (hk : 0 < k) :
    Psi R k = decide (k % 7 ≠ 2) := by
  have bits : (fun s => !(u R s)) = (fun s : Nat => s % 2 == 0) := by
    funext s
    rw [gate]
    by_cases h : s % 2 = 1
    · simp [h]
    · simp [show s%2 = 0 by omega]
  rw [Psi,bits,←etherLeft3_eq_Theta, zrow_zero_of_pos _ hk,etherLeft,ite_eq_right (by omega)]
  have small := Nat.mod_lt k (by decide : 0 < 7)
  change (etherTable.getD ((3+6*k)%7) []).getD (3%4) false = _
  have res : (3+6*k)%7 = (3+6*(k%7))%7 := by omega
  rw [res]
  interval_cases h : k % 7 <;> decide

theorem support_of_prefix (R : Nat → Bool) (h : lockedPrefix R) (k : Nat) (hk : 0 < k) :
    Psi R k = decide (k % 7 ≠ 2) := support_of_kicks R (kicks R h) k hk

/-- The first black beyond width W. -/
def nextBlack (W : Nat) := if (W+1)%7 = 2 then W+2 else W+1

private theorem next_spec (W : Nat) : W < nextBlack W ∧ nextBlack W ≤ W+2 ∧
    (nextBlack W)%7 ≠ 2 ∧ ∀ i, W < i → i < nextBlack W → i % 7 = 2 := by
  unfold nextBlack
  split <;> rename_i h <;> refine ⟨by omega,by omega,by omega,?_⟩ <;> intro i lo hi <;> omega

/-- Every western row with white tail beyond W fails at or before the first
black western depth past W, at most W+2, even for an infinite eastern input. -/
theorem break_by (R L : Nat → Bool) (W : Nat) (h : lockedPrefix R)
    (west : ∀ i, W < i → L i = false) : ∃ d, 0 < d ∧ d ≤ nextBlack W ∧ d ≤ W+2 ∧
      (∀ t < d, evol (glue L R) t 0 = altCol t) ∧ evol (glue L R) d 0 ≠ altCol d := by
  obtain ⟨lt,le,nonwhite,_⟩ := next_spec W
  let witness : Nat → Prop := fun i => 0 < i ∧ L i ≠ Psi R i
  have endMismatch : witness (nextBlack W) := by
    refine ⟨by omega,?_⟩
    rw [west _ lt,support_of_prefix R h _ (by omega)]
    simp [nonwhite]
  have existsd : ∃ i, witness i := ⟨_,endMismatch⟩
  classical
  let d := Nat.find existsd
  have hd : witness d := Nat.find_spec existsd
  have least : d ≤ nextBlack W := Nat.find_min' existsd endMismatch
  have prefixEq (i : Nat) (pos : 1 ≤ i) (prior : i < d) : L i = Psi R i := by
    by_contra ne
    exact Nat.find_min existsd prior ⟨pos,ne⟩
  exact ⟨d,hd.1,least,by omega,exact_death_center hd.1 prefixEq hd.2⟩

/-- Truncating the exact west attains this bound. The W+2 branch occurs precisely
when W+1 has residue two. -/
theorem sharp (R : Nat → Bool) (W : Nat) (h : lockedPrefix R) :
    let y := glue (truncate (Psi R) W) R
    (∀ t < nextBlack W, evol y t 0 = altCol t) ∧
      evol y (nextBlack W) 0 ≠ altCol (nextBlack W) := by
  obtain ⟨lt,_,nonwhite,before⟩ := next_spec W
  refine truncation_death R lt ?_ ?_
  · rw [support_of_prefix R h _ (by omega)]; simp [nonwhite]
  · intro k hk hb
    rw [support_of_prefix R h _ (by omega)]; simp [before k hk hb]

end Rule30Submission.EasternEther
