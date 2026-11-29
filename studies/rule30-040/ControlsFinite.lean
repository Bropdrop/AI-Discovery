import Controls
import R033
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.FiniteFusion
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private def first (f g : Nat→Bool) (d : Nat) : Prop :=
  (∀j : Fin d,f j.val=g j.val) ∧ f d≠g d

private instance (f g : Nat→Bool) (d : Nat) : Decidable (first f g d) := by
  unfold first; infer_instance

/-- First differing western depth, eastern depth, mask tick and center tick
at two ages of a single spacetime diagram. Initial center counts as depth 0. -/
def comparison (field : Nat→Int→Bool) (a b L R h t : Nat) :=
  first (fun j=>field a (- (j:Int))) (fun j=>field b (- (j:Int))) L ∧
  first (fun j=>field a j) (fun j=>field b j) R ∧
  first (fun j=>field (a+j) 0 || field (a+j) 1) (fun j=>field (b+j) 0 || field (b+j) 1) h ∧
  first (fun j=>field (a+j) 0) (fun j=>field (b+j) 0) t

private instance (f : Nat→Int→Bool) (a b l r h t : Nat) : Decidable (comparison f a b l r h t) := by
  unfold comparison; infer_instance

private def read_ (t : Nat) (x : Int) := (Rule30Window.row 24 t).testBit (x+24).toNat

private theorem exact_ (t : Nat) (x : Int) (age : t≤24) (inside : -24≤x) :
    cell t x=read_ t x := by
  have ht:=Rule30Window.row_testBit 24 t age (x+24).toNat
  simpa [read_,Int.toNat_of_nonneg (show 0≤x+24 by omega)] using ht.symm

private theorem copy {f g f' g' : Nat→Bool} {d : Nat} (a : ∀j≤d,f j=f' j)
    (b : ∀j≤d,g j=g' j) (hit : first f' g' d) : first f g d := by
  exact ⟨fun j=>(a j.val j.isLt.le).trans ((hit.1 j).trans (b j.val j.isLt.le).symm),
    fun eq=>hit.2 ((a d le_rfl).symm.trans (eq.trans (b d le_rfl)))⟩

private theorem actual {a b l r h t : Nat} (older : a≤b) (cap : b+max h t≤24)
    (width : l≤24) (certificate : comparison read_ a b l r h t) :
    comparison cell a b l r h t := by
  refine ⟨copy ?_ ?_ certificate.1,copy ?_ ?_ certificate.2.1,
    copy ?_ ?_ certificate.2.2.1,copy ?_ ?_ certificate.2.2.2⟩
  all_goals intro j small
  all_goals first | exact exact_ _ _ (by omega) (by omega) |
    exact congrArg₂ Bool.or (exact_ _ _ (by omega) (by omega)) (exact_ _ _ (by omega) (by omega))

/-- At singleton ages 5 and 13 the west splits six layers before the east.
At ages 4 and 8 the east splits earlier, yet the west depth still gives the
correct mask tick during the common center prefix. -/
theorem two_orders : comparison cell 5 13 2 8 2 2 ∧ comparison cell 4 8 3 1 2 4 :=
  ⟨actual (by decide) (by decide) (by decide) (by decide +kernel),
   actual (by decide) (by decide) (by decide) (by decide +kernel)⟩

/-- Every prescribed center word starting black, through any requested
horizon, can be reproduced by two genuine finite seeds with identical western
halves and opposite immediate eastern neighbors. The complete observed masks
agree through the whole horizon. -/
theorem finite_pair (c : Nat→Bool) (on : c 0=true) (H : Nat) :
    ∃ x y : Int→Bool,(∀ p,p< -(H:Int)-1 ∨ (H:Int)+1<p → x p=false ∧ y p=false) ∧
      (∀p,p≤0 → x p=y p) ∧ x 1≠y 1 ∧
      (∀t≤H,evol x t 0=c t ∧ evol y t 0=c t ∧
        (evol x t 0 || evol x t 1)=(evol y t 0 || evol y t 1)) := by
  obtain ⟨u,v,clock,west,east,_,_,hidden⟩:=FusionControl.arbitrary_clock c on
  let crop (w:Int→Bool) (p:Int):=if -(H:Int)-1≤p ∧ p≤(H:Int)+1 then w p else false
  have keep (w : Int→Bool) (t : Nat) (small:t≤H) (p : Int) (lo:0≤p) (hi:p≤1) :
      evol (crop w) t p=evol w t p :=
    CounterLift.light _ _ _ _ (fun z l r=>ite_eq_left ⟨by omega,by omega⟩)
  refine ⟨crop u,crop v,?_,?_,?_,?_⟩
  · intro p hp; exact ⟨ite_eq_right (by omega),ite_eq_right (by omega)⟩
  · intro p hp; simp [crop,west p hp]
  · simpa [crop,show -(H:Int)-1≤1 by omega,show (1:Int)≤H+1 by omega] using east
  · intro t ht
    rw [keep _ _ ht 0 (by decide) (by decide),keep _ _ ht 0 (by decide) (by decide),
      keep _ _ ht 1 (by decide) (by decide),keep _ _ ht 1 (by decide) (by decide)]
    exact ⟨(clock t).1,(clock t).2,hidden t⟩

end Rule30Submission.FiniteFusion
