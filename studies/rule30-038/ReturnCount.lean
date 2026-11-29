import Return
import VacuumCount
import Rule30Equivalents.Preimages

namespace Rule30Submission.ReturnCount
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30InverseSpatialPeriod
open Rule30Equivalents.Preimages VacuumTree Function

private def C (x : VacuumTree.Row) := G x ∨ x=white ∨ x=black

private theorem before_black (x : VacuumTree.Row) (h : F x=black) : G x := by
  have img (j : Int) : rule (x j) (x (j+1)) (x (j+2))=true := by
    have h' := congrFun h (j+1)
    simpa only [F,evol,Int.add_sub_cancel,show j+1+1=j+2 by omega,black] using h'
  have local_ : ∀a b c d e : Bool,rule a b c=true → rule b c d=true → rule c d e=true → a=d := by decide
  refine ⟨?_,3,by decide,by decide,fun j=>?_⟩
  · unfold Nonconstant
    by_contra! all_
    have a := img 0
    have eq₁ : x 0=x (0+1) := by exact all_ _ _
    have eq₂ : x 0=x (0+2) := by exact all_ _ _
    rw [←eq₁,←eq₂] at a
    have c : ∀ z:Bool,rule z z z≠true := by decide
    exact c _ a
  · change x (j+3)=x j
    exact (local_ _ _ _ _ _ (img j) (by simpa only [show j+1+1=j+2 by omega,show j+1+2=j+3 by omega] using img (j+1))
      (by simpa only [show j+2+1=j+3 by omega,show j+2+2=j+4 by omega] using img (j+2))).symm

private theorem cclosed (x : VacuumTree.Row) : C (F x) → C x := by
  rintro (hg|hw|hb)
  · exact Or.inl (closed _ hg)
  · exact Or.inr ((preimage_white x).mp hw)
  · exact Or.inl (before_black _ hb)

private theorem once (x : VacuumTree.Row) (hx : C x) : Fiber.Counts F 1 x 3 := by
  classical
  rcases hx with hg|rfl|rfl
  · obtain ⟨A,c,eq⟩ := Fiber.grouped closed pairBound forced_five 0 1 x hg
    exact ⟨A,(by simpa using c : A.card≤2).trans (by decide),eq⟩
  · refine ⟨{VacuumTree.white,VacuumTree.black},Finset.card_le_two.trans (by decide),fun a=>?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,iterate_one]
    exact (preimage_white a).symm
  · let w (j : Int) := extendLeft black 0 (third j)
    refine ⟨{w 0,w 1,w 2},Finset.card_le_three,fun a=>?_⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton,iterate_one,Int.zero_add,w,F]
      using (evol_one_eq_iff_of_eventually_black (y:=black) (N:=0) (fun _ _=>rfl) a).symm

/-- All complete Rule 30 ancestors of the vacuum, without a prior
period or support restriction on the ancestral row. -/
theorem actual (n r : Nat) : Fiber.Counts F (5*n+r) white (34*16^n*3^r) := by
  apply VacuumCount.vacuum (G:=G) (C:=C) white black cclosed _ once _
  · exact Or.inr (Or.inl rfl)
  · intro x h bad
    exact h.resolve_left bad
  · intro x hx
    simpa using Fiber.grouped closed pairBound forced_five 1 0 x hx

end Rule30Submission.ReturnCount
