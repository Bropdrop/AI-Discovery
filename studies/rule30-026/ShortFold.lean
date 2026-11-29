import FoldPeriod
import WestShort

namespace Rule30Submission.ShortFold
open Rule30Submission.MovingPoly Rule30Submission.EastFold Rule30Submission.FoldPeriod
open scoped BigOperators

private theorem sum_period
    (coeff_zero : ∀ k s : Nat, k<2*s → (kernel k).coeff s=0)
    (stable : ∀ k s : Nat, k≤2*s+17 → (kernel (k+64)).coeff (s+32)=(kernel k).coeff s)
    (words : ∀ k s : Nat, 2*s≤k → 528≤k →
      eastern (19+(k+64)) (18+(s+32))=eastern (19+k) (18+s))
    (dead : ∀ k s : Nat, s<32 → 528≤k → eastern (19+(k+64)) (18+s)=false)
    (k : Nat) (large : 528≤k) : total (k+64)=total k := by
  have translate (s : Nat) : term (k+64) (s+32)=term k s := by
    by_cases cap : 2*s≤k
    · by_cases near : k≤2*s+17
      · simp only [term,stable _ _ near,words _ _ cap large]
      · have zero : eastern (19+k) (18+s)=false := by
          have f := fold k s 0 (dvd_zero _)
          simpa only [Nat.zero_add,ite_eq_right (by omega : ¬k≤17+2*s)] using f
        simp [term,words _ _ cap large,zero]
    · simp [term,coeff_zero k s (by omega),coeff_zero (k+64) (s+32) (by omega)]
  unfold total
  rw [show k+64+1=32+(k+1+32) by omega,Finset.sum_range_add]
  have initial : ∑ s ∈ Finset.range 32,term (k+64) s=0 := by
    apply Finset.sum_eq_zero
    intro s hs; simp [term,dead _ _ (Finset.mem_range.mp hs) large]
  rw [initial,zero_add]
  simp only [show ∀ s, term (k+64) (32+s)=term k s from
    fun s => (congrArg (term (k+64)) (Nat.add_comm 32 s)).trans (translate s)]
  rw [Finset.sum_range_add]
  have finalPart : ∑ s ∈ Finset.range 32,term k (k+1+s)=0 := by
    apply Finset.sum_eq_zero
    intro s _; simp [term,coeff_zero k (k+1+s) (by omega)]
  rw [finalPart,add_zero]

private theorem high (k s : Nat) (within : k≤2*s+17) :
    (kernel (k+64)).coeff (s+32)=(kernel k).coeff s := by
  have e := High.high_coeff 5 k s (by norm_num; omega)
  norm_num only [Nat.reducePow,Nat.reduceMul] at e
  exact e

theorem depth_period (k : Nat) (large : 528≤k) : total (k+64)=total k :=
  sum_period High.coeff_zero high WestShort.early_word WestShort.early_vanish k large

theorem aligned_depth_period (k d e : Nat) (large : 528≤k)
    (phase : 2^(19+k)∣d) (phase' : 2^(19+(k+64))∣e) :
    action (k+64) (eastern (19+(k+64))) (e+18)=action k (eastern (19+k)) (d+18) := by
  have b := (aligned_total _ _ phase').trans ((depth_period k large).trans (aligned_total _ _ phase).symm)
  exact (by decide : ∀ a b : Bool, MovingEval.bit a=MovingEval.bit b → a=b) _ _ b

theorem aligned_block_zero (k d : Nat) (large : 528≤k) (phase : 2^(19+k+127)∣d) :
    ∑ j ∈ Finset.range 128,
      MovingEval.bit (action (k+j) (eastern (19+(k+j))) (d+18))=0 := by
  have loc (j : Nat) (hj : j<128) : 2^(19+(k+j))∣d :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega)) phase
  calc
    _ = ∑ j ∈ Finset.range 128, total (k+j) := by
      apply Finset.sum_congr rfl
      intro j hj; exact aligned_total _ _ (loc j (Finset.mem_range.mp hj))
    _ = 0 := by
      rw [show (128:Nat)=64+64 by decide,Finset.sum_range_add]
      simp only [show ∀ j, total (k+(64+j))=total (k+j) from fun j => by
        rw [show k+(64+j)=k+j+64 by omega,depth_period _ (by omega)]]
      exact CharTwo.add_self_eq_zero _

end Rule30Submission.ShortFold
