import R019

namespace Rule30Submission.BondClock
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory

-- Bond at east depth j+1. The east-edge bond itself is identically white.
def source (j t : Nat) := Q t ((t:Int)-(j+1:Nat))

private theorem product (j t : Nat) : source j t=(R (j+1) t && R j t) := by
  unfold source Q R
  rw [show (t:Int)-(j+1:Nat)+1=t-j by omega]

theorem doubling_difference (j p t : Nat) (before : Per j p) (after_ : ¬Per (j+1) p) :
    xor (source j (t+p)) (source j t) = R j t := by
  rw [product,product,before,antiperiod before after_]
  cases R (j+1) t <;> cases R j t <;> rfl

-- For an arbitrary positive lag, take the first diagonal failing to repeat.
private theorem frontier (p : Nat) (hp : 0<p) : ∃ j, Per j p ∧ ¬Per (j+1) p := by
  classical
  have ex : ∃ j, ¬Per j p := by
    refine ⟨2*p,fun h => ?_⟩
    have := period_gt (by omega : 1≤2*p) hp h
    omega
  obtain ⟨j,eqn⟩ : ∃ j,Nat.find ex=j+1 := by
    have z : Nat.find ex ≠ 0 := by
      intro he; have v := Nat.find_spec ex; rw [he] at v; exact v (per_zero p)
    exact ⟨Nat.find ex-1,by omega⟩
  refine ⟨j,?_,?_⟩
  · by_contra contra
    have := Nat.find_min' ex contra; omega
  · simpa only [eqn] using Nat.find_spec ex

private theorem one (j : Nat) : ∃ t, R j t=true := by
  cases j with
  | zero => exact ⟨0,R_zero 0⟩
  | succ j => exact ⟨_,R_half (by omega : 1≤j+1)⟩

theorem no_common_lag (p : Nat) (hp : 0<p) :
    ∃ j, ∀ T, ∃ t≥T, source j (t+p) ≠ source j t := by
  obtain ⟨j,h,n⟩ := frontier p hp
  obtain ⟨s,black⟩ := one j
  refine ⟨j,fun T => ⟨s+T*p,?_,?_⟩⟩
  · have e := Nat.mul_le_mul_left T hp
    omega
  · have v := doubling_difference j p (s+T*p) h n
    rw [h.mul T s,black] at v
    intro eqn
    simp [eqn] at v

private theorem repeat_tail {f : Nat → Bool} {T r : Nat} (h : ∀ t≥T,f (t+r)=f t)
    (k t : Nat) (late_ : T≤t) : f (t+k*r)=f t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega),ih]

-- The same genuine bond rules out every candidate period through a given bound.
theorem unbounded_least_period (limit : Nat) :
    ∃ j, ∀ r, 0<r → r≤limit → ∀ T, ∃ t≥T, source j (t+r) ≠ source j t := by
  obtain ⟨j,fail⟩ := no_common_lag limit.factorial (Nat.factorial_pos _)
  refine ⟨j,fun r pos small T => ?_⟩
  by_contra! all_match
  obtain ⟨k,hk⟩ := Nat.dvd_factorial pos small
  obtain ⟨t,late_,diff⟩ := fail T
  apply diff
  rw [hk,Nat.mul_comm r k]
  exact repeat_tail all_match k t late_

end Rule30Submission.BondClock
