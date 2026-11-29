import EasternCross

namespace Rule30Submission.EasternOverlap
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EasternFront Rule30Submission.EasternRay

/-- At a common first fork the middle color selects the outward gates of both
short comparisons. A black middle reads the two outside rows separately. A
white middle supplies the same outward bit to both comparisons. -/
theorem shared_gate {a b c : Half} {t r : Nat}
    (ab : First a b t r) (bc : First b c t r) :
    (outer a b t r,outer b c t r) =
    (if b t r then (a t (r+1),c t (r+1)) else (b t (r+1),b t (r+1))) := by
  exact (show ∀ A B C e f g : Bool,A≠B → B≠C →
      ((if A then f else e),(if B then g else f)) =
      (if B then (e,g) else (f,f)) by decide) _ _ _ _ _ _ ab.2.2 bc.2.2

/-- With a black inward gate and a black middle fork, an outer disagreement
forces a strict retreat on exactly one side and a hold on the other, whenever
both next fronts exist. The long comparison has moved to the short depth. -/
theorem split {a b c : Half} {t r u v : Nat}
    (sa : Step a) (sb : Step b) (sc : Step c)
    (ab : First a b t r) (bc : First b c t r)
    (ab' : First a b (t+1) u) (bc' : First b c (t+1) v)
    (dark : a t (r-1)=true) (middle : b t r=true) (far : a t (r+1)≠c t (r+1)) :
    ((r<u ∧ v=r) ∨ (u=r ∧ r<v)) ∧ First a c (t+1) r := by
  have gateB : b t (r-1)=true := (ab.2.1 _ (by have:=ab.1;omega)).symm.trans dark
  have ends:=shared_gate ab bc
  rw [middle] at ends
  obtain ⟨ga,gb⟩:=Prod.mk.inj ends
  have s:=classify sa sb ab ab'
  have q:=classify sb sc bc bc'
  have disj : (r<u ∧ v=r) ∨ (u=r ∧ r<v) := by
    cases ha:a t (r+1) <;> cases hc:c t (r+1)
    · exact (far (ha.trans hc.symm)).elim
    · exact Or.inr ⟨s.2.1 dark (ga.trans ha),q.2.2.1 gateB (gb.trans hc)⟩
    · exact Or.inl ⟨s.2.2.1 dark (ga.trans ha),q.2.1 gateB (gb.trans hc)⟩
    · exact (far (ha.trans hc.symm)).elim
  refine ⟨disj,ab.1,?_,?_⟩
  · intro j h
    rcases disj with m|m <;> exact (ab'.2.1 _ (by omega)).trans (bc'.2.1 _ (by omega))
  · rcases disj with ⟨m,rfl⟩|⟨rfl,m⟩
    · rw [ab'.2.1 _ m];exact bc'.2.2
    · rw [←bc'.2.1 _ m];exact ab'.2.2

/-- Agreement until the specified deadline, with a center discrepancy at that tick. -/
def Arrives (x y : Int→Bool) (p : Int) (n : Nat) : Prop :=
  (∀ s<n,evol x s p=evol y s p) ∧ evol x n p≠evol y n p

/-- A launch-row-only exclusion for three overlapping comparisons. When the
middle first fork is black and both western deadlines have exactly one tick
of slack, the outer disagreement forces one specified short comparison to
break at the deadline. No center or gate observations after launch are used. -/
theorem forced_arrival (x y z : Int→Bool) (p : Int) (r : Nat)
    (wx : Timing.westAt x y p 0 (r+1)) (wy : Timing.westAt y z p 0 (r+1))
    (ex : First (half x p) (half y p) 0 r) (ey : First (half y p) (half z p) 0 r)
    (dark : x (p+(r-1:Nat))=true) (middle : y (p+r)=true)
    (far : x (p+(r+1:Nat))≠z (p+(r+1:Nat))) :
    (x (p+(r+1:Nat))=true ∧ Arrives x y p (r+1)) ∨
    (z (p+(r+1:Nat))=true ∧ Arrives y z p (r+1)) := by
  have dark' : y (p+(r-1:Nat))=true :=
    (ex.2.1 (r-1) (by have:=ex.1;omega)).symm.trans dark
  have ends:=shared_gate ex ey
  change (_,_)=(if y (p+r) then (x (p+(r+1:Nat)),z (p+(r+1:Nat))) else _) at ends
  rw [middle] at ends
  obtain ⟨gx,gy⟩:=Prod.mk.inj ends
  cases h:x (p+(r+1:Nat)) with
  | true => exact Or.inl ⟨rfl,EasternCross.double_cut_arrival x y p r wx ex dark (gx.trans h)⟩
  | false =>
    have yes:z (p+(r+1:Nat))=true := by cases hz:z (p+(r+1:Nat)) <;> simp_all
    exact Or.inr ⟨yes,EasternCross.double_cut_arrival y z p r wy ey dark' (gy.trans yes)⟩

end Rule30Submission.EasternOverlap
