import PastDiscrepancy
import ResetTail

namespace Rule30Submission.Separation
open Ruliology.CellularAutomata Rule30Jen Rule30Submission
open PastDiscrepancy LimitPair

/-- The alternative for each specific co-recurrent fork. Either every
integer-time slice differs arbitrarily far east, or a one-step merger has a
common output tail avoiding every Rule 30 reset pattern 0 1^(3k+1) 0. -/
theorem candidate_alternative {N P : Nat} (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (u v : ReservoirCount.Word (4*P)) (member : (u,v)∈PairTree.candidates P)
    (together : LiftedFork.Together N P (4*P) u v) :
    ∃ U V : World, Sampled N P U ∧ Sampled N P V ∧
      (∀ s : Int, U (s,0)=V (s,0)) ∧
      (∀ j : Fin (4*P), U (0,(j.val+1:Nat))=u j ∧ V (0,(j.val+1:Nat))=v j) ∧
      ((∀ s : Int, ∀ A, ∃ j≥A, off U V s j) ∨
       ∃ s B : Int, (∀ A, ∃ j≥A, off U V s j) ∧
         (∀ x≥B, U (s+1,x)=V (s+1,x)) ∧
         ∀ x≥B, ∀ k : Nat, ¬ResetTail.Reset (fun j=>U (s+1,j)) x (3*k+1)) := by
  classical
  obtain ⟨U,V,realU,realV,reads,past⟩ := candidate_ancestors pos per u v member together
  refine ⟨U,V,realU,realV,same_phase_center pos per realU realV,reads,?_⟩
  by_cases spread : ∀ s : Int, ∀ A, ∃ j≥A, off U V s j
  · exact Or.inl spread
  · obtain ⟨t,old,ends⟩ := first_merge past (Classical.not_forall.mp spread)
    push Not at ends
    obtain ⟨A,cap⟩ := ends
    let f (x : Int) := U (t,x)
    let g (x : Int) := V (t,x)
    have ef (x : Int) : ResetTail.step f x=U (t+1,x) := (dynamics pos realU t x).symm
    have eg (x : Int) : ResetTail.step g x=V (t+1,x) := (dynamics pos realV t x).symm
    have equal (x : Int) (hx : x≥(A: Int)+1) : U (t+1,x)=V (t+1,x) := by
      have conv : (((x-1).toNat+1:Nat):Int)=x := by omega
      have h := not_ne_iff.mp (cap (x-1).toNat (by omega))
      simpa only [conv] using h
    have same (x : Int) (hx : x≥(A:Int)+1) : ResetTail.step f x=ResetTail.step g x := by rw [ef,eg]; exact equal x hx
    have far (B : Int) : ∃ x≥B, f x≠g x := by
      obtain ⟨j,large,bad⟩ := old B.toNat
      exact ⟨((j+1:Nat):Int),by omega,bad⟩
    obtain ⟨B,avoid⟩ := ResetTail.forbidden f g ((A:Int)+1) same far
    refine Or.inr ⟨t,max ((A:Int)+1) B,old,fun x hx=>equal _ (by omega),?_⟩
    intro x hx k
    have row : ResetTail.step f=(fun j=>U (t+1,j)) := funext ef
    rw [←row]
    exact avoid x (by omega) k

end Rule30Submission.Separation
