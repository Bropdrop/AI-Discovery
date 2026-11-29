import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30Diagonals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Rule30Submission.Collision
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals

abbrev Row := Int → Bool
def one (p : Int) : Row := fun z => decide (z=p)
def two (l r : Int) : Row := fun z => one l z || one r z
def bond (v : Row) (n : Nat) (y : Int) := evol v n y && evol v n (y+1)
def fieldBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem cone (u v : Row) (n : Nat) (y : Int)
    (same : ∀ z, y-n≤z → z≤y+n → u z=v z) : evol u n y=evol v n y := by
  induction n generalizing y with
  | zero => exact same y (by omega) (by omega)
  | succ n ih =>
    unfold evol
    rw [ih (y-1) (fun z a b => same z (by omega) (by omega)),
        ih y (fun z a b => same z (by omega) (by omega)),
        ih (y+1) (fun z a b => same z (by omega) (by omega))]

theorem translate (p : Int) (n : Nat) (y : Int) :
    evol (one p) n y=cell n (y-p) := by
  induction n generalizing y with
  | zero => simp [evol,one,cell,sub_eq_zero]
  | succ n ih =>
    simp only [evol,cell,ih,show y-1-p=y-p-1 by omega,show y+1-p=y-p+1 by omega]

theorem outside (p : Int) (n : Nat) (y : Int) (h : p<y-n ∨ y+n<p) :
    evol (one p) n y=false := by
  rw [translate]
  rcases h with h|h
  · exact cell_eq_false_of_gt _ _ (by omega)
  · exact cell_eq_false_of_lt _ _ (by omega)

private theorem agrees_left (l r : Int) (n : Nat) (y : Int) (h : y+n<r) :
    evol (two l r) n y=evol (one l) n y := by
  apply cone
  intro z a b
  simp [two,one,show z≠r by omega]

private theorem agrees_right (l r : Int) (n : Nat) (y : Int) (h : l<y-n) :
    evol (two l r) n y=evol (one r) n y := by
  apply cone
  intro z a b
  simp [two,one,show z≠l by omega]

-- At separation 2t+1 all cell observations through age t are additive across the seeds.
theorem cells_before (t n : Nat) (x y : Int) (h : n≤t) :
    evol (two (x-t) (x+1+t)) n y =
      xor (evol (one (x-t)) n y) (evol (one (x+1+t)) n y) := by
  by_cases e : y+n<x+1+t
  · rw [agrees_left _ _ _ _ e,outside _ _ _ (Or.inr e),Bool.xor_false]
  · have w : x-t<y-n := by omega
    rw [agrees_right _ _ _ _ w,outside _ _ _ (Or.inl w),Bool.false_xor]

-- The adjacent-black products have exactly one mixed contribution through the same age.
theorem contact (t n : Nat) (x y : Int) (h : n≤t) :
    xor (bond (two (x-t) (x+1+t)) n y)
      (xor (bond (one (x-t)) n y) (bond (one (x+1+t)) n y)) =
      decide (n=t ∧ y=x) := by
  by_cases east : y+1+n<x+1+t
  · simp only [bond,agrees_left _ _ _ _ (by omega : y+n<x+1+t),agrees_left _ _ _ _ east,
        outside _ _ _ (Or.inr east),Bool.and_false,Bool.xor_false,Bool.xor_self,
        decide_eq_false (by omega : ¬(n=t ∧ y=x))]
  by_cases west : x-t<y-n
  · simp only [bond,agrees_right _ _ _ _ west,agrees_right _ _ _ _ (by omega : x-t<y+1-n),
        outside _ _ _ (Or.inl west),Bool.false_and,Bool.false_xor,Bool.xor_self,
        decide_eq_false (by omega : ¬(n=t ∧ y=x))]
  obtain ⟨rfl,rfl⟩ : n=t ∧ y=x := by omega
  simp only [bond,agrees_left _ _ _ _ (by omega : y+n<y+1+n),
    agrees_right _ _ _ _ (by omega : y-n<y+1-n),
    outside _ _ _ (Or.inr (by omega : y+n<y+1+n)),
    outside _ _ _ (Or.inl (by omega : y-n<y+1-n)),Bool.and_false,Bool.false_and]
  have re : cell n (n:Int)=true := by simpa [R] using R_zero n
  simp [translate,show y-(y-n)=(n:Int) by omega,show y+1-(y+1+n)= -(n:Int) by omega,
    re,cell_left_edge]

def readMask (m : Finset (Nat × Int)) (v : Row) : ZMod 2 :=
  ∑ p ∈ m, fieldBit (bond v p.1 p.2)

private theorem plus (a b : Bool) : fieldBit (xor a b)=fieldBit a+fieldBit b := by
  cases a <;> cases b <;> decide

-- Probing at the last chosen event recovers its coefficient without contamination by any earlier event.
theorem isolate (m : Finset (Nat × Int)) (t : Nat) (x : Int)
    (last : ∀ p ∈ m,p.1≤t) (hit : (t,x) ∈ m) :
    readMask m (two (x-t) (x+1+t)) +
      (readMask m (one (x-t)) + readMask m (one (x+1+t))) = 1 := by
  simp only [readMask,←Finset.sum_add_distrib,←plus]
  calc
    _ = ∑ p ∈ m, fieldBit (decide (p.1=t ∧ p.2=x)) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [contact t _ x _ (last p hp)]
    _ = 1 := by
      rw [Finset.sum_eq_single (t,x)]
      · simp [fieldBit]
      · intro b hb ne
        have ng : ¬(b.1=t ∧ b.2=x) := fun hh => ne (Prod.ext hh.1 hh.2)
        simp [ng,fieldBit]
      · exact fun no => (no hit).elim

theorem separation (m : Finset (Nat × Int)) (h : m.Nonempty) :
    ∃ l r : Int, l<r ∧ (readMask m (one l)≠0 ∨ readMask m (one r)≠0 ∨
                           readMask m (two l r)≠0) := by
  obtain ⟨⟨t,x⟩,hit,top⟩ := m.exists_max_image Prod.fst h
  refine ⟨x-t,x+1+t,by omega,?_⟩
  have eqn := isolate m t x top hit
  by_contra! z
  rw [z.1,z.2.1,z.2.2] at eqn
  exact (by decide : (0:ZMod 2)+(0+0)≠1) eqn

end Rule30Submission.Collision
