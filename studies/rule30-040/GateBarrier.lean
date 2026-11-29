import EasternRay

namespace Rule30Submission.GateBarrier
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.EasternFront Rule30Submission.EasternRay

/-- The length of a guaranteed common eastern prefix. The walk uses just one
physical orbit. At a black tip it waits; at a white tip it moves one site inward.
Depth zero is absorbing. -/
def depth (u : Half) (k : Nat) : Nat → Nat
  | 0 => k
  | t+1 => let q := depth u k t; if u t q then q else q-1

/-- All eastern completions agreeing initially through k and driven by the
same center through H agree on this entire moving interval. -/
theorem protected_prefix {u v : Half} (hu : Step u) (hv : Step v) (k H : Nat)
    (initial : ∀j≤k,u 0 j=v 0 j) (clock : ∀t≤H,u t 0=v t 0) :
    ∀j≤depth u k H,u H j=v H j := by
  induction H with
  | zero => exact initial
  | succ t ih =>
    have prev:=ih (fun s hs=>clock s (by omega))
    intro j bound
    cases j with
    | zero => exact clock _ le_rfl
    | succ l =>
      set q := depth u k t with hq
      change l+1 ≤ (if u t q then q else q-1) at bound
      have old (j : Nat) (hj : j≤q) := prev j hj
      cases on_ : u t q with
      | false =>
        rw [on_] at bound
        simp at bound
        rw [hu,hv,old l (by omega),old (l+1) (by omega),old (l+2) (by omega)]
      | true =>
        rw [on_] at bound
        simp at bound
        by_cases inner : l+2≤q
        · rw [hu,hv,old l (by omega),old (l+1) (by omega),old (l+2) inner]
        · have tip : l+1=q := by omega
          have commonTip := old (l+1) bound
          rw [hu,hv,←old l (by omega),←commonTip,tip,on_]
          simp [rule]

private theorem depth_next (u : Half) (k t : Nat) : depth u k (t+1)≤depth u k t := by
  simp only [depth]; split <;> omega

/-- The guaranteed interval and the western front jointly predict the exact
first center discrepancy. The later center trace is not an input. -/
theorem missed_deadline (x y : Int→Bool) (p : Int) (h k : Nat)
    (west : Timing.westAt x y p 0 (h+1))
    (initial : ∀j≤k,x (p+j)=y (p+j))
    (stall : 0 < depth (half x p) k h) :
    (∀s≤h,evol x s p=evol y s p) ∧ evol x (h+1) p≠evol y (h+1) p := by
  have active (t : Nat) (ht : t≤h) : 0 < depth (half x p) k t := by
    have mono := antitone_nat_of_succ_le (depth_next (half x p) k)
    exact lt_of_lt_of_le stall (mono ht)
  have strip (n : Nat) (bound : n≤h) :
      (∀s≤n,evol x s p=evol y s p) ∧ Timing.westAt x y p n (h-n+1) := by
    induction n with
    | zero => exact ⟨fun s hs=>by simpa [show s=0 by omega] using west.1 0 (by omega),by simpa using west⟩
    | succ n ih =>
      obtain ⟨old,front⟩:=ih (by omega)
      have east := protected_prefix (physical_step x p) (physical_step y p) k n
        (by simpa [half,evol] using initial) (fun t ht=>by simpa [half] using old t ht) 1 (active n (by omega))
      change evol x n (p+1)=evol y n (p+1) at east
      have west1 :=front.1 1 (by omega)
      change evol x n (p-1)=evol y n (p-1) at west1
      have co : evol x (n+1) p=evol y (n+1) p := by rw [evol,evol,west1,old n le_rfl,east]
      refine ⟨fun s hs=>?_,?_⟩
      · by_cases hsn : s≤n
        · exact old s hsn
        · simpa [show s=n+1 by omega] using co
      · have adv:=Timing.advance x y p n (h-(n+1)) (by convert front using 1; omega) co
        exact adv
  obtain ⟨old,front⟩:=strip h le_rfl
  have east := protected_prefix (physical_step x p) (physical_step y p) k h
    (by simpa [half,evol] using initial) (fun t ht=>by simpa [half] using old t ht) 1 stall
  change evol x h (p+1)=evol y h (p+1) at east
  have lit : evol x h (p-1)≠evol y h (p-1) := by simpa using front.2
  refine ⟨old,?_⟩
  rw [evol,evol,old h le_rfl,east]
  exact fun eq=>lit (Bool.xor_left_inj.mp eq)

end Rule30Submission.GateBarrier
