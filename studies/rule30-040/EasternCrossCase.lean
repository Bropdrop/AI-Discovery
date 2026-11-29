import EasternCross
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.EasternCrossCase
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EasternCross Rule30Submission.EasternRay Rule30Submission.EasternFront

private def packed (t : Nat) (p : Int) := (Rule30Window.row 24 t).testBit (p+24).toNat

private theorem site (t : Nat) (ht : t≤24) (p : Int) (hp : -24≤p) :
    cell t p=packed t p := by
  have bit:=Rule30Window.row_testBit 24 t ht (p+24).toNat
  simpa [packed,Int.toNat_of_nonneg (show 0≤p+24 by omega)] using bit.symm

private def Test (x y : Int→Bool) : Prop :=
  (∀ j:Fin 3,x (-(j.val:Int))=y (-(j.val:Int))) ∧ x (-3)≠y (-3) ∧
  (∀ j:Fin 2,x j.val=y j.val) ∧ x 2≠y 2 ∧ x 1=true ∧
  (if x 2 then y 3 else x 3)=true

private instance decTest (x y : Int→Bool) : Decidable (Test x y) := by unfold Test;infer_instance

private theorem transfer (x y r s : Int→Bool)
    (l : ∀p:Int,-3≤p → p≤3 → x p=r p) (m : ∀p:Int,-3≤p → p≤3 → y p=s p)
    (cert : Test r s) : Test x y := by
  obtain ⟨A,B,C,D,E,F⟩:=cert
  refine ⟨fun j=> (l _ (by omega) (by omega)).trans ((A j).trans (m _ (by omega) (by omega)).symm),
    ?_,fun j=>(l _ (by omega) (by omega)).trans ((C j).trans (m _ (by omega) (by omega)).symm),?_,?_,?_⟩
  · rw [l (-3) (by decide) (by decide),m (-3) (by decide) (by decide)]; exact B
  · rw [l 2 (by decide) (by decide),m 2 (by decide) (by decide)];exact D
  · exact (l 1 (by decide) (by decide)).trans E
  · rw [l 2 (by decide) (by decide),l 3 (by decide) (by decide),m 3 (by decide) (by decide)];exact F

private theorem conclusions (x y : Int→Bool) (data_ : Test x y) :
    Timing.westAt x y 0 0 3 ∧ First (half x 0) (half y 0) 0 2 ∧
    charge (half x 0) (half y 0) 0 2=2 ∧
    (∀s<3,evol x s 0=evol y s 0) ∧ evol x 3 0≠evol y 3 0 := by
  obtain ⟨A,B,C,D,E,F⟩:=data_
  have w : Timing.westAt x y 0 0 3 := by
    refine ⟨fun j h=>?_,B⟩
    simpa only [evol,Int.zero_sub] using A ⟨j,h⟩
  have e : First (half x 0) (half y 0) 0 2 := by
    refine ⟨by decide,fun j h=>?_,D⟩
    simpa only [half,evol,Int.zero_add] using C ⟨j,h⟩
  have dark : outer (half x 0) (half y 0) 0 2=true := F
  have cost : charge (half x 0) (half y 0) 0 2=2 := by
    change (if x 1 then (if (if x 2 then y 3 else x 3) then 2 else 1) else 0)=2
    rw [E,F];rfl
  exact ⟨w,e,cost,double_cut_arrival x y 0 2 w e E dark⟩

private theorem launch (a : Nat) : ∀n j, evol (cell a) n j=cell (a+n) j := by
  intro n
  induction n with
  | zero => simp [evol]
  | succ n ih => intro j;rw [show a+(n+1)=a+n+1 by omega,evol,cell,ih,ih,ih]

/-- Real singleton launch rows 13 and 24 exhibit the two-tick penalty.
Their first center difference occurs at offset three, despite the head start
of the eastern disagreement. Only seven sites on each launch row were tested. -/
theorem singleton_test :
    Timing.westAt (cell 13) (cell 24) 0 0 3 ∧ First (half (cell 13) 0) (half (cell 24) 0) 0 2 ∧
    charge (half (cell 13) 0) (half (cell 24) 0) 0 2=2 ∧
    (∀s<3,cell (13+s) 0=cell (24+s) 0) ∧ cell 16 0≠cell 27 0 := by
  have cert : Test (packed 13) (packed 24) := by decide +kernel
  have check_:=transfer (cell 13) (cell 24) (packed 13) (packed 24)
    (fun j lo _=>site 13 (by decide) j (by omega)) (fun j lo _=>site 24 le_rfl j (by omega)) cert
  obtain ⟨a,b,c,pre,miss⟩:=conclusions _ _ check_
  exact ⟨a,b,c,fun s hs=>by simpa only [launch] using pre s hs,by simpa only [launch] using miss⟩

end Rule30Submission.EasternCrossCase
