import Collective

namespace Rule30Submission.SparseScaling
open Ruliology.CellularAutomata Rule30Diagonals Rule30LeftReset
open Rule30Submission.GlobalRank Rule30Submission.NonlinearParity Rule30Submission.DiagonalRefinement
open Rule30Submission.CollectiveResiduals

/-- The last common column of blocks cancels coefficient by coefficient. -/
theorem strip_mask_difference (q u k h t a : ℕ) :
    blockMask q u (k+1) h t a + blockMask q u k h (t+q) a = packetWeight q u a t h := by
  unfold blockMask
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_mul,zero_mul,Nat.add_zero]
  simp_rw [show ∀ j, t+(j*q+q)=t+q+j*q by intro j; omega]
  linear_combination CharTwo.add_self_eq_zero (∑ j ∈ Finset.range k,packetWeight q u a (t+q+j*q) h)

theorem edge_bits (q : ℕ) (aged : 10≤q) (even : 2∣q) :
    rightLag q (2*q-3) 0=false ∧ rightLag q (2*q-2) 0=false ∧ rightLag q (2*q) 0=true := by
  have west (j : ℕ) (hj : j≤3) : rightLag q (2*q-j) 0=D j 10 := by
    obtain ⟨k,hk⟩ := even
    have r : R (2*q-j) 0=false := by unfold R; apply Rule30Jen.cell_eq_false_of_lt; omega
    unfold rightLag; rw [r,Nat.zero_add,Bool.false_xor]
    have eq : R (2*q-j) q=D j q := by unfold R D; congr 1; omega
    rw [eq]
    have clock := improved_onset 1 j (by omega)
    have h := periodic_iter clock (k-5) 10 (by decide)
    convert h using 2 <;> simp at * <;> omega
  rw [west 3 (by decide),west 2 (by decide),(right_lag_packet q (by omega)).1]
  decide +kernel

/-- The scaled comparison at original exponents I=8 and references 10,12,14
has zero combined readout. The terminal bit disappears exactly. -/
theorem scaled_even_readout :
    residual 324 4164 + residual 1092 4164=0 := by
  unfold Rule30Submission.CollectiveResiduals.residual
  have eq : sample 4164 324=sample 4164 1092 := by
    have packed (m k : ℕ) : sample m k=bit ((Rule30Window.row (time m k) (time m k)).testBit (depth k)) := by
      rw [Rule30Window.row_testBit _ _ le_rfl]; rfl
    rw [packed,packed]; decide +kernel
  rw [eq,CharTwo.add_self_eq_zero]

 /-- Doubling a settled multiple of the clock preserves its west suffix. -/
theorem doubled_west (q u j : ℕ) (div : 2^u ∣ q) (age : 10*(2^u-1)≤q)
    (inside : j<2*q) (band : j≤6*u) :
    rightLag (2*q) (2*(2*q)-j) 0=rightLag q (2*q-j) 0 := by
  have west (s : ℕ) (hs : j<2*s) : rightLag s (2*s-j) 0=D j s := by
    have w : R (2*s-j) 0=false := by unfold R; apply Rule30Jen.cell_eq_false_of_lt; omega
    unfold rightLag; rw [w,Nat.zero_add,Bool.false_xor]; unfold R D; congr 1; omega
  rw [west _ (by omega),west _ inside]
  obtain ⟨l,hl⟩ := div
  have h := periodic_iter (improved_onset u j band) l q age
  rwa [Nat.mul_comm l,←hl,←Nat.two_mul] at h

end Rule30Submission.SparseScaling
