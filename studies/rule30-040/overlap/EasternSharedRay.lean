import EasternOverlap
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

namespace Rule30Submission.EasternSharedRay
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30ZeroBoundaryBarriers
open Rule30Submission.EasternFront Rule30Submission.EasternRay

private theorem firstHold {u v : Half} (hu : Step u) (hv : Step v) (t h : Nat)
    (e : First u v t (h+1)) (clock : u (t+1) 0=v (t+1) 0)
    (gate : u t h=true) (outward : outer u v t (h+1)=false) :
    First u v (t+1) (h+1) := by
  refine ⟨by omega,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact clock
    | succ j =>
      rw [hu,hv,←e.2.1 j (by omega),←e.2.1 (j+1) (by omega)]
      by_cases pre : j+2<h+1
      · rw [e.2.1 (j+2) pre]
      · rw [show j+1=h by omega,gate];simp [rule]
  · rw [hu,hv,←e.2.1 h (by omega)]
    exact (show ∀ a b c d f : Bool,b≠d → (if b then f else c)=false →
      rule a b c≠rule a d f by decide) _ _ _ _ _ e.2.2 outward

/-- The remaining fastest diagonal after the shared gate closes. -/
def OpenRay (x : Int→Bool) (p : Int) (h : Nat) : Prop :=
  ∀ s≤h,evol x (1+s) (p+(h-s:Nat))=false

/-- At one tick of slack, a black first gate leaves just two requirements
for cancellation at the western deadline. All gates in the second requirement
belong to a single background even when both launch rows differ outside. -/
theorem one_slack (x y : Int→Bool) (p : Int) (h : Nat)
    (west : Timing.westAt x y p 0 (h+2)) (east : First (half x p) (half y p) 0 (h+1))
    (dark : x (p+h)=true) :
    (∀ s<h+2,evol x s p=evol y s p) ∧
    (evol x (h+2) p=evol y (h+2) p ↔
      outer (half x p) (half y p) 0 (h+1)=false ∧ OpenRay x p h) := by
  cases out : outer (half x p) (half y p) 0 (h+1) with
  | true =>
    obtain ⟨pre,dis⟩:=EasternCross.double_cut_arrival x y p (h+1) west east (by simpa using dark) out
    exact ⟨pre,by simp [dis]⟩
  | false =>
    have center : evol x 1 p=evol y 1 p := by
      change rule (x (p-1)) (x p) (x (p+1))=rule (y (p-1)) (y p) (y (p+1))
      have left : x (p-1)=y (p-1) := west.1 1 (by omega)
      have mid : x p=y p := by simpa [evol] using west.1 0 (by omega)
      rw [←left,←mid]
      cases h with
      | zero => simp only [Nat.cast_zero,Int.add_zero] at dark; simp [rule,dark]
      | succ n => rw [show x (p+1)=y (p+1) by simpa [half,evol] using east.2.1 1 (by omega)]
    have e1 : First (half (evol x 1) p) (half (evol y 1) p) 0 (h+1) :=
      firstHold (physical_step x p) (physical_step y p) 0 h east
        (by simpa [half] using center) dark out
    have w1 : Timing.westAt (evol x 1) (evol y 1) p 0 (h+1) :=
      Timing.advance x y p 0 h west center
    obtain ⟨early,gates⟩:=EasternCross.balanced_row (evol x 1) (evol y 1) p h w1 e1
    simp only [evol_restart] at early gates
    refine ⟨?_,?_⟩
    · intro s hs
      cases s with
      | zero => simpa [evol] using west.1 0 (by omega)
      | succ j => simpa only [Nat.add_comm 1 j] using early j (by omega)
    · simpa only [OpenRay,true_and,show 1+(h+1)=h+2 by omega] using gates

/-- Both eastern corrections must pass the same remaining ray, measured only
on the shared middle row. This exactly characterizes joint silence up to the
common western deadline. It allows simultaneous cancellation. -/
theorem shared_ray (x y z : Int→Bool) (p : Int) (h : Nat)
    (wx : Timing.westAt x y p 0 (h+2)) (wz : Timing.westAt y z p 0 (h+2))
    (ex : First (half x p) (half y p) 0 (h+1)) (ez : First (half y p) (half z p) 0 (h+1))
    (dark : y (p+h)=true) :
    ((∀s≤h+2,evol x s p=evol y s p) ∧ (∀s≤h+2,evol y s p=evol z s p)) ↔
    OpenRay y p h ∧
    (if y (p+(h+1:Nat)) then x (p+(h+2:Nat))=false ∧ z (p+(h+2:Nat))=false
     else y (p+(h+2:Nat))=false) := by
  have sw : Timing.westAt y x p 0 (h+2) := ⟨fun j b=>(wx.1 j b).symm,Ne.symm wx.2⟩
  have se : First (half y p) (half x p) 0 (h+1) := ⟨ex.1,fun j b=>(ex.2.1 j b).symm,Ne.symm ex.2.2⟩
  obtain ⟨earlyX,endX⟩:=one_slack y x p h sw se dark
  obtain ⟨earlyZ,endZ⟩:=one_slack y z p h wz ez dark
  have endpoint :
      ((∀s≤h+2,evol x s p=evol y s p) ∧ (∀s≤h+2,evol y s p=evol z s p)) ↔
        (evol y (h+2) p=evol x (h+2) p ∧ evol y (h+2) p=evol z (h+2) p) := by
    constructor
    · rintro ⟨a,b⟩;exact ⟨(a _ le_rfl).symm,b _ le_rfl⟩
    · rintro ⟨a,b⟩
      exact ⟨fun s hs=>by rcases Nat.lt_or_eq_of_le hs with k|rfl;exact (earlyX _ k).symm;exact a.symm,
        fun s hs=>by rcases Nat.lt_or_eq_of_le hs with k|rfl;exact earlyZ _ k;exact b⟩
  rw [endpoint,endX,endZ]
  change (((if y (p+(h+1:Nat)) then x (p+(h+2:Nat)) else y (p+(h+2:Nat)))=false ∧ _) ∧
       ((if y (p+(h+1:Nat)) then z (p+(h+2:Nat)) else y (p+(h+2:Nat)))=false ∧ _)) ↔ _
  cases y (p+(h+1:Nat)) <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> tauto

end Rule30Submission.EasternSharedRay
