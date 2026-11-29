import R029

namespace Rule30Submission.RigidityControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift

private def word (mask : Nat) (i : ZMod 8) := mask.testBit i.val
def background (mask : Nat) (x : Int) := word mask (x : ZMod 8)
private def orbit (mask : Nat) : Nat → ZMod 8 → Bool
  | 0,i => word mask i
  | n+1,i => rule (orbit mask n (i-1)) (orbit mask n i) (orbit mask n (i+1))
private def readout (mask t : Nat) (i : ZMod 8) := orbit mask t i && orbit mask t (i+1)

private theorem exact_row (mask t : Nat) (x : Int) : evol (background mask) t x=orbit mask t (x:ZMod 8) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [evol,ih,Int.cast_add,Int.cast_sub,Int.cast_one,orbit]

private theorem exact_bond (mask t : Nat) (x : Int) : bond (background mask) t x=readout mask t (x:ZMod 8) := by
  simp only [bond,exact_row,Int.cast_add,Int.cast_one,readout]

/-- Both second snapshots have a black bond at residues 1 and 6. All input
    bonds agree everywhere, but a third-snapshot prediction differs at 5. -/
theorem recurrent_markers :
    (∀ x : Int, bond (background 84) 0 x=false ∧ bond (background 130) 0 x=false ∧
      bond (background 84) 1 x=background 66 x ∧ bond (background 130) 1 x=background 66 x) ∧
    bond (background 84) 2 5=false ∧ bond (background 130) 2 5=true := by
  simp only [exact_bond,background]
  exact ⟨fun x => (by decide +kernel : ∀ i : ZMod 8, readout 84 0 i=false ∧ readout 130 0 i=false ∧
    readout 84 1 i=word 66 i ∧ readout 130 1 i=word 66 i) (x:ZMod 8),
    by decide +kernel,by decide +kernel⟩

private def restrict (mask R : Nat) (x : Int) :=
  if -(R:Int)-3≤x ∧ x≤(R:Int)+3 then background mask x else false

private theorem retained (mask R t : Nat) (x : Int) (small : t≤2) (a : -(R:Int)≤x) (b : x≤R) :
    bond (restrict mask R) t x=bond (background mask) t x := by
  unfold bond
  have bit (y : Int) (lo : x≤y) (hi : y≤x+1) : evol (restrict mask R) t y=evol (background mask) t y := by
    apply light
    intro z l r
    rw [restrict,ite_eq_left (by constructor <;> omega)]
  rw [bit x (le_refl _) (by omega),bit (x+1) (by omega) (le_refl _)]

theorem finite_windows (R : Nat) (wide : 5≤R) :
    ∃ u v : Row, Bounded u ∧ Bounded v ∧
      (∀ x : Int, -(R:Int)≤x → x≤R → bond u 0 x=false ∧ bond v 0 x=false ∧
        bond u 1 x=background 66 x ∧ bond v 1 x=background 66 x) ∧
      bond u 2 5=false ∧ bond v 2 5=true := by
  have bound (mask : Nat) : Bounded (restrict mask R) := by
    refine ⟨R+3,?_⟩
    intro x h
    rw [restrict,ite_eq_right (by omega : ¬(-(R:Int)-3≤x ∧ x≤(R:Int)+3))]
  refine ⟨restrict 84 R,restrict 130 R,bound _,bound _,?_,?_,?_⟩
  · intro x l r
    simp only [retained _ _ 0 _ (by decide) l r,retained _ _ 1 _ (by decide) l r]
    exact recurrent_markers.1 x
  · rw [retained _ _ _ _ (by decide) (by omega) (by omega)]
    exact recurrent_markers.2.1
  · rw [retained _ _ _ _ (by decide) (by omega) (by omega)]
    exact recurrent_markers.2.2

end Rule30Submission.RigidityControl
