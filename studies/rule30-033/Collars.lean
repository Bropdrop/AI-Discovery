import SeedInvariant

namespace Rule30Submission.Collars
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.SeedInvariant

/-- Copy the requested row on [-n,n], change the singleton bit at n+1,
and reproduce the singleton everywhere else. -/
def patch (v : Row) (n A : Nat) (x : Int) :=
  if x=(n:Int)+1 then !cell A x
  else if -(n:Int)≤x ∧ x≤n then v x else cell A x

private theorem central (v : Row) (n A : Nat) (x : Int) (l : -(n:Int)≤x) (r : x≤n) :
    patch v n A x=v x := by
  simp only [patch,ite_eq_right (show x≠(n:Int)+1 by omega),ite_eq_left (And.intro l r)]

private theorem far (v : Row) (n A : Nat) (x : Int) (outside : x< -(n:Int) ∨ (n:Int)+1<x) :
    patch v n A x=cell A x := by
  simp only [patch,ite_eq_right (show x≠(n:Int)+1 by omega),
    ite_eq_right (show ¬(-(n:Int)≤x ∧ x≤n) by omega)]

private theorem separate (v : Row) (n A : Nat) : patch v n A ((n:Int)+1)≠cell A ((n:Int)+1) := by
  simp [patch]

private theorem tip (A : Nat) : cell A (A:Int)=true := by
  simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero A

private theorem left_bound (f : Row) (a b x : Int) (outside : ∀ z,z<a ∨ b<z → f z=false)
    (on : f x=true) : a≤x ∧ x≤b := by
  by_contra! missed
  have off:=outside x (by omega)
  rw [on] at off
  contradiction

private theorem parameters (v : Row) (A s : Nat) (y : Int) (box : Hull v (-(A:Int)) A)
    (same : ∀ x,v x=cell s (x-y)) : s=A ∧ y=0 := by
  have dark (x : Int) (off : x< -(s:Int) ∨ (s:Int)<x) : cell s x=false := by
    rcases off with a|b
    · exact cell_eq_false_of_lt _ _ a
    · exact Rule30Diagonals.cell_eq_false_of_gt _ _ b
  have first:=left_bound _ _ _ _ dark ((same (-(A:Int))).symm.trans box.1)
  have last:=left_bound _ _ _ _ dark ((same (A:Int)).symm.trans box.2.1)
  have west:=left_bound _ _ _ (y-s) box.2.2 (by
    rw [same,show y-(s:Int)-y= -(s:Int) by omega,cell_left_edge])
  have east:=left_bound _ _ _ (y+s) box.2.2 (by
    rw [same,show y+(s:Int)-y=(s:Int) by omega,tip])
  omega

private theorem later (A t : Nat) (x : Int) : evol (cell A) t x=cell (A+t) x := by
  have init : evol seed A =cell A:=funext (evol_seed A)
  rw [←init,←CounterLift.shift,evol_seed]

/-- All exterior cells on both sides agree for all future ticks. The
designated eastern discrepancy follows their boundary at unit speed. -/
theorem moving (v : Row) (n A t : Nat) :
    evol (patch v n A) t ((n:Int)+1+t)≠cell (A+t) ((n:Int)+1+t) ∧
    ∀ x : Int,x< -(n:Int)-t ∨ (n:Int)+1+t<x → evol (patch v n A) t x=cell (A+t) x := by
  constructor
  · rw [←later]
    apply CounterLift.tip_flip
    · intro z low high
      exact far _ _ _ z (Or.inr (by omega))
    · simpa only [show (n:Int)+1+t-t=n+1 by omega] using separate v n A
  · intro x outside
    rw [←later]
    apply CounterLift.light
    exact fun z lo hi=>far _ _ _ z (by omega)

/-- The observation box through H, distance W, is prescribed independently
of both centered singleton collars. Each collar includes the occupied edge
and the next R interior sites at every future time. The first possible
eastern site outside the matched half-row remains a discrepancy forever. -/
theorem shadow (v : Row) (H W R A : Nat) (room : H+W+1+R<A) :
    let w:=patch v (H+W) A
    Hull w (-(A:Int)) A ∧ Outside w ∧
    (∀ t≤H,∀ x : Int,-(W:Int)≤x → x≤W → evol w t x=evol v t x) ∧
    (∀ t : Nat,∀ x : Int,x≤ -(A:Int)-t+R ∨ (A:Int)+t-R≤x →
      evol w t x=cell (A+t) x) ∧
    (∀ t : Nat,evol w t ((H+W:Nat)+1+(t:Int))≠cell (A+t) ((H+W:Nat)+1+(t:Int))) := by
  let n:=H+W
  let w:=patch v n A
  have hull : Hull w (-(A:Int)) A := by
    refine ⟨(far v n A _ (Or.inl (by dsimp [n]; omega))).trans (cell_left_edge A),
      (far v n A _ (Or.inr (by dsimp [n]; omega))).trans (tip A),?_⟩
    intro z off
    rw [show w z=cell A z from far _ _ _ z (by dsimp [n]; omega)]
    rcases off with a|b
    · exact cell_eq_false_of_lt _ _ a
    · exact Rule30Diagonals.cell_eq_false_of_gt _ _ b
  refine ⟨hull,?_,?_,?_,?_⟩
  · rintro ⟨h,s,y,equal⟩
    obtain ⟨_,initial⟩:=(orbit_test w _ _ hull h s y).mp equal
    obtain ⟨age,center⟩:=parameters w A (s-h) y hull initial
    have fixed:=initial ((n:Int)+1)
    rw [age,center,Int.sub_zero] at fixed
    exact separate v n A fixed
  · intro t age x lo hi
    apply CounterLift.light
    intro z left_ right_
    exact central v n A z (by dsimp [n]; omega) (by dsimp [n]; omega)
  · intro t x band
    exact (moving v n A t).2 x (by dsimp [n]; omega)
  · intro t
    exact (moving v n A t).1

end Rule30Submission.Collars
