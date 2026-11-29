import Region
import FringeFold

namespace Rule30Submission.PhysicalBand
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Diamond
open Rule30Submission.EastFold Rule30Submission.RayAction Rule30Submission.MovingPoly
open Rule30Submission.MovingEval
open scoped BigOperators

def band (k : Nat) : Nat → Nat → Field
  | 0,_ => fun _ => false
  | n+1,t => add (band k n t) (ray (19+(k+n)) (eastern (19+(k+n))) t)

theorem band_site (k n t : Nat) (x : Int) :
    band k n t x=(if 19+(k:Int)≤(t:Int)-x ∧ (t:Int)-x<19+k+n then Q t x else false) := by
  induction n with
  | zero => simp [band]
  | succ n ih =>
    simp only [band,add,ih,ray,eastern]
    by_cases h : x=(t:Int)-(19+(k+n):Nat)
    · rw [decide_eq_true h,Bool.true_and,h,
        ite_eq_right (by omega),ite_eq_left (by constructor <;> omega),Bool.false_xor]
    · rw [decide_eq_false h,Bool.false_and,Bool.xor_false]
      by_cases e : 19+(k:Int)≤(t:Int)-x ∧ (t:Int)-x<19+k+n
      · rw [ite_eq_left e,ite_eq_left (by constructor <;> omega)]
      · rw [ite_eq_right e,ite_eq_right (by omega)]

private theorem quiet (d t : Nat) (x : Int) : response (fun _ _ => false) d t x=false := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more d ih jh => simp [response,ih,jh]

private theorem bit_add (a b : Bool) : bit (xor a b)=bit a+bit b := by
  cases a <;> cases b <;> decide

private theorem band_sum (k n d : Nat) (wide : k+n<d) :
    bit (response (band k n) d (18+d) 0)=
      ∑ j ∈ Finset.range n,bit (action (k+j) (eastern (19+(k+j))) (d+18)) := by
  induction n with
  | zero =>
    change bit (response (fun _ _ => false) d (18+d) 0)=_
    simp [quiet,bit]
  | succ n ih =>
    change bit (response (fun t => add (band k n t) (ray (19+(k+n)) (eastern (19+(k+n))) t)) d (18+d) 0)=_
    rw [Region.linear,bit_add,ih (by omega),Finset.sum_range_succ,
      show response (ray (19+(k+n)) (eastern (19+(k+n)))) d (18+d) 0=
        action (k+n) (eastern (19+(k+n))) (d+18) from by
          simpa only [Nat.add_comm 18 d] using actual_layer (k+n) d (by omega)]

theorem physical_zero (k d : Nat) (large : 528≤k) (wide : k+64<d) (phase : 2^(19+k+63)∣d) :
    response (band k 64) d (18+d) 0=false := by
  have op := (band_sum k 64 d wide).trans (FringeFold.aligned_block_zero k d large phase)
  exact (by decide : ∀ b : Bool, bit b=0 → b=false) _ op

def removed (k n : Nat) (t : Nat) : Field := add (Q t) (band k n t)

theorem removed_site (k n t : Nat) (x : Int) :
    removed k n t x=(if 19+(k:Int)≤(t:Int)-x ∧ (t:Int)-x<19+k+n then false else Q t x) := by
  rw [removed,add,band_site]
  split <;> simp

theorem aggregate_unchanged (k d : Nat) (large : 528≤k) (wide : k+64<d) (phase : 2^(19+k+63)∣d) :
    response (removed k 64) d (18+d) 0=bonds d (18+d) 0 := by
  have reads (m t : Nat) : response Q m t 0=bonds m t 0 := by
    induction m using Nat.twoStepInduction generalizing t with
    | zero => rfl
    | one => rfl
    | more m ih jh => simp [response,bonds,ih,jh]
  unfold removed
  rw [Region.linear,physical_zero _ _ large wide phase,Bool.xor_false,reads]

end Rule30Submission.PhysicalBand
