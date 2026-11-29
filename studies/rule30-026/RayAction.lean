import Scale
import MovingPoly
import EastFold

namespace Rule30Submission.RayAction
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.MovingPoly
open Rule30Submission.EastFold

def ray (h : Nat) (f : Nat → Bool) (t : Nat) : Field :=
  fun x => decide (x=(t:Int)-h) && f t

abbrev readRay (h : Nat) (f : Nat → Bool) (d t : Nat) := response (ray h f) d t 0

private theorem far (h : Nat) (f : Nat → Bool) (d t : Nat)
    (outside : (d:Int)≤(t:Int)-h) : readRay h f d t=false := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => simp only [readRay,response,ray,decide_eq_false (by omega : (0:Int)≠(t:Int)-h),Bool.false_and]
  | more n ih jh =>
    change xor (xor (xor (readRay h f (n+1) (t+1)) (readRay h f (n+1) t))
      (readRay h f n t)) (xor (ray h f t (0-(n+1:Nat))) (ray h f t (0+(n+1:Nat))))=false
    simp only [ih t (by omega),jh t (by omega),jh (t+1) (by omega),ray,
      decide_eq_false (by omega : (0:Int)-(n+1:Nat)≠(t:Int)-h),
      decide_eq_false (by omega : (0:Int)+(n+1:Nat)≠(t:Int)-h),Bool.false_and,Bool.xor_false]

private theorem outer (h : Nat) (f : Nat → Bool) (r t : Nat) (pos : 0<r)
    (off : (r:Int)=(t:Int)-h) : readRay h f (r+1) t=f t := by
  obtain ⟨j,rfl⟩ : ∃ j,r=j+1 := ⟨r-1,by omega⟩
  change xor (xor (xor (readRay h f (j+1) (t+1)) (readRay h f (j+1) t)) (readRay h f j t))
    (xor (ray h f t (0-(j+1:Nat))) (ray h f t (0+(j+1:Nat))))=_
  simp only [far h f _ _ (by omega : ((j+1:Nat):Int)≤(t+1:Nat)- (h:Int)),
    far h f _ _ (by omega : ((j+1:Nat):Int)≤(t:Int)-h),
    far h f _ _ (by omega : (j:Int)≤(t:Int)-h),ray,
    decide_eq_false (by omega : (0:Int)-(j+1:Nat)≠(t:Int)-h),
    decide_eq_true (by omega : (0:Int)+(j+1:Nat)=(t:Int)-h),Bool.false_and,Bool.true_and,Bool.false_xor]

theorem ray_mask (h : Nat) (f : Nat → Bool) (k r t : Nat) (pos : 0<r)
    (off : (r:Int)=(t:Int)-h) : readRay h f (r+k+1) t=action k f t := by
  induction k using Nat.twoStepInduction generalizing r t with
  | zero => exact outer h f r t pos off
  | one =>
    change xor (xor (xor (readRay h f (r+1) (t+1)) (readRay h f (r+1) t)) (readRay h f r t))
      (xor (ray h f t (0-(r+1:Nat))) (ray h f t (0+(r+1:Nat))))=_
    simp only [outer h f r t pos off,far h f _ _ (by omega : ((r+1:Nat):Int)≤(t+1:Nat)-(h:Int)),
      far h f _ _ (by omega : (r:Int)≤(t:Int)-h),ray,
      decide_eq_false (by omega : (0:Int)-(r+1:Nat)≠(t:Int)-h),
      decide_eq_false (by omega : (0:Int)+(r+1:Nat)≠(t:Int)-h),Bool.false_and,Bool.false_xor,Bool.xor_false,action,MovingPoly.read]
  | more k ih jh =>
    let j := r+k+1
    rw [show r+(k+2)+1=j+2 by dsimp [j]; omega]
    change xor (xor (xor (readRay h f (j+1) (t+1)) (readRay h f (j+1) t)) (readRay h f j t))
      (xor (ray h f t (0-(j+1:Nat))) (ray h f t (0+(j+1:Nat))))=_
    have a : readRay h f (j+1) (t+1)=action k f (t+1) := by
      rw [show j+1=(r+1)+k+1 by dsimp [j]; omega]
      exact ih _ _ (by omega) (by omega)
    have b : readRay h f (j+1) t=action (k+1) f t := by
      rw [show j+1=r+(k+1)+1 by dsimp [j]; omega]
      exact jh _ _ pos off
    have c := ih r t pos off
    simp only [a,b,show readRay h f j t=action k f t from c,ray,
      decide_eq_false (by dsimp [j]; omega : (0:Int)-(j+1:Nat)≠(t:Int)-h),
      decide_eq_false (by dsimp [j]; omega : (0:Int)+(j+1:Nat)≠(t:Int)-h),
      Bool.false_and,Bool.xor_false,action,MovingPoly.read]
    simp [Bool.xor_comm]

theorem actual_layer (k d : Nat) (wide : k+1<d) :
    readRay (19+k) (eastern (19+k)) d (18+d)=action k (eastern (19+k)) (18+d) := by
  have id : d=(d-k-1)+k+1 := by omega
  conv_lhs => arg 3; rw [id]
  exact ray_mask _ _ _ _ _ (by omega) (by omega)

-- This actual ray supplies the required odd bit by itself throughout an infinite subprogression.
theorem eastern_twenty_one (d : Nat) (wide : 3<d) (alignD : 2^21∣d) :
    readRay 21 (eastern 21) d (18+d)=true := by
  have h := actual_layer 2 d wide
  change readRay 21 (eastern 21) d (18+d)=action (3*2^0-1) (eastern 21) (18+d) at h
  rw [shifted_read] at h
  rw [h]
  have a := EastFold.align 2 1 d alignD
  change eastern 21 (d+18+1)=eastern 21 19 at a
  rw [show 18+d+2^0=d+18+1 by omega,a]
  decide +kernel

end Rule30Submission.RayAction
