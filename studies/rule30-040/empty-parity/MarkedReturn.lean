import EmptyPreimage

namespace Rule30Submission.MarkedReturn
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EmptyReturnFront Rule30Submission.EmptyReturnPreimage

/-- Two successive black visits, an empty eastern pair at the second, a white
next center, and the specified center value one further tick later. -/
def event (x : Row) (k : Nat) (out : Bool) : Prop :=
  x 0 = true ∧ (∀ j < k, evol x (j+1) 0 = false) ∧ evol x (k+1) 0 = true ∧
  Empty (evol x (k+1)) 2 ∧ evol x (k+2) 0 = false ∧ evol x (k+3) 0 = out

/-- The launch-row word. The last eastern pair may be 01, 10, or 11. -/
def antecedent (x : Row) (k : Nat) (out : Bool) : Prop :=
  x (-(k:Int)-3) = out ∧ x (-(k:Int)-2) = oddBit k ∧ x (-(k:Int)-1) = false ∧
  (∀ p : Int, -(k:Int) ≤ p → p ≤ k+1 → x p = true) ∧
  (x ((k:Int)+2) || x ((k:Int)+3)) = true

private theorem black_cone (x : Row) (k : Nat) (p : Int)
    (inCone : ∀ j : Int, p-((k:Int)+1) ≤ j → j ≤ p+((k:Int)+1) → x j = true) :
    evol x (k+1) p = false := by
  induction k generalizing p with
  | zero =>
    change rule (x (p-1)) (x p) (x (p+1)) = false
    rw [inCone (p-1) (by omega) (by omega),inCone p (by omega) (by omega),
      inCone (p+1) (by omega) (by omega)]; rfl
  | succ k ih =>
    change rule (evol x (k+1) (p-1)) (evol x (k+1) p) (evol x (k+1) (p+1)) = false
    rw [ih (p-1) (fun j h₁ h₂ => inCone j (by omega) (by omega)),
      ih p (fun j h₁ h₂ => inCone j (by omega) (by omega)),
      ih (p+1) (fun j h₁ h₂ => inCone j (by omega) (by omega))]; rfl

private theorem recover (x : Row) (k : Nat)
    (right : ∀ j : Nat, j ≤ k+1 → x (j:Int) = true)
    (whites : ∀ j < k, evol x (j+1) 0 = false) (back : evol x (k+1) 0 = true) :
    x (-(k:Int)-1) = false ∧ (∀ p : Int, -(k:Int) ≤ p → p ≤ k+1 → x p = true) := by
  have grow (m : Nat) (bound : m ≤ k) : ∀ p : Int, -(m:Int) ≤ p → p ≤ k+1 → x p = true := by
    induction m with
    | zero =>
      intro p lo hi
      have nonneg : 0 ≤ p := by omega
      have h := right p.toNat (by omega)
      simpa [Int.toNat_of_nonneg nonneg] using h
    | succ m ih =>
      have prev := ih (by omega)
      have next : x (-(m:Int)-1) = true := by
        cases value : x (-(m:Int)-1) with
        | true => rfl
        | false =>
          obtain ⟨_,_,_,front,_,_⟩ := return_profile x m value
            (fun p lo hi => prev p lo (by omega))
          rw [whites m (by omega)] at front
          contradiction
      intro p lo hi
      by_cases old : -(m:Int) ≤ p
      · exact prev p old hi
      · simpa only [show p= -(m:Int)-1 by omega] using next
  have solid := grow k (by omega)
  refine ⟨?_,solid⟩
  cases bit : x (-(k:Int)-1) with
  | false => rfl
  | true =>
    have z := black_cone x k 0 fun j lo hi => by
      by_cases old : -(k:Int) ≤ j
      · exact solid j old (by omega)
      · simpa only [show j= -(k:Int)-1 by omega] using bit
    rw [back] at z; contradiction

/-- Complete two-sided, arbitrary-gap classification. The entire matched event
and its output are equivalent to a single finite word condition on the older row. -/
theorem classified (x : Row) (k : Nat) (out : Bool) :
    event x k out ↔ antecedent x k out := by
  constructor
  · rintro ⟨bc,whites,back,empty,next,last⟩
    obtain ⟨right,edge⟩ := (empty_return_iff x k bc whites).1 empty
    obtain ⟨hole,solid⟩ := recover x k right whites back
    obtain ⟨_,_,left,_,_,_⟩ := return_profile x k hole solid
    change rule (evol x (k+1) (-1)) (evol x (k+1) 0) (evol x (k+1) 1) = false at next
    rw [left,back] at next
    have gateTest (q p r : Bool) : rule (xor (!q) p) true r = false → q = p := by decide +revert
    have gate := gateTest _ _ _ next
    obtain ⟨_,_,readout⟩ := return_readout x k hole solid gate
    rw [edge] at readout
    exact ⟨(by simpa using readout.symm.trans last),gate,hole,solid,edge⟩
  · rintro ⟨value,gate,hole,solid,edge⟩
    obtain ⟨whites,_,_,back,_,_⟩ := return_profile x k hole solid
    obtain ⟨_,next,readout⟩ := return_readout x k hole solid gate
    have bc := solid 0 (by omega) (by omega)
    have empty := (empty_return_iff x k bc whites).2 ⟨fun j hj => solid (j:Int) (by omega) (by omega),edge⟩
    exact ⟨bc,whites,back,empty,next,by simpa [value,edge] using readout⟩

/-- At two consecutive black center visits the eastern pair cannot be empty at both. -/
theorem marks_separated (x : Row) (k : Nat) (bc : x 0 = true)
    (whites : ∀ j < k, evol x (j+1) 0 = false) (endMark : Empty (evol x (k+1)) 2) :
    x 1 = true := (empty_return_iff x k bc whites |>.1 endMark).1 1 (by omega)

/-- The additive control fails the return rule already at g=1 on a finite seed. -/
theorem rule150_control :
    let x := seedWith 0 false true
    event x 0 false ∧ xor (xor (x (-1)) (x 0)) (x 1) = false := by
  dsimp only
  refine ⟨(classified _ _ _).2 ?_,by decide +kernel⟩
  refine ⟨by decide,by decide,by decide,?_,by decide⟩
  intro p lo hi
  have choice : p=0 ∨ p=1 := by omega
  rcases choice with rfl | rfl <;> decide

end Rule30Submission.MarkedReturn
