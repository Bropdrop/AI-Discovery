import OverlapStencil

namespace Rule30Submission.OverlapIdeal
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.OverlapStencil
open Rule30Submission.CounterLift
open scoped symmDiff

def cells (m : Mask) (u : Row) := read (fun n x=>fieldBit (evol u n x)) m

private def slide (a : Int) (u : Row) : Row := fun x=>u (x+a)

private theorem translated (a : Int) (u : Row) (n : Nat) (x : Int) :
    evol (slide a u) n x=evol u n (x+a) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [evol,ih,show x-1+a=x+a-1 by omega,show x+1+a=x+a+1 by omega]

private theorem rhs (u : Row) (n : Nat) (x : Int) :
    fieldBit (bond u n x)=fieldBit (evol u (n+1) x)+fieldBit (evol u n (x-1))+
      fieldBit (evol u n x)+fieldBit (evol u n (x+1)) := by
  exact (by decide : ∀ a b c : Bool,fieldBit (b && c)=
    fieldBit (rule a b c)+fieldBit a+fieldBit b+fieldBit c) _ _ _

private theorem lift_read (m : Mask) (u : Row) :
    readMask m u=cells m (evol u 1)+cells m (slide (-1) u)+cells m u+cells m (slide 1 u) := by
  simp only [readMask,cells,OverlapStencil.read,rhs,translated,←CounterLift.shift,Finset.sum_add_distrib]
  simp only [Nat.add_comm 1,sub_eq_add_neg]

private theorem slide_bounded (a : Int) (u : Row) (b : Bounded u) : Bounded (slide a u) := by
  obtain ⟨k,e⟩:=b
  refine ⟨k+a.natAbs,fun x h=>e _ ?_⟩
  have l := (@Int.le_natAbs a)
  have r := (@Int.le_natAbs (-a))
  simp only [Int.natAbs_neg] at r
  omega

private theorem next_bounded (u : Row) (b : Bounded u) : Bounded (evol u 1) := by
  obtain ⟨k,e⟩:=b
  refine ⟨k+1,?_⟩
  intro x h
  simp only [evol,rule,e (x-1) (by omega),e x (by omega),e (x+1) (by omega)]
  rfl

private theorem bounded_one (x : Int) : Bounded (one x) := by
  refine ⟨x.natAbs,fun z h=>decide_eq_false ?_⟩
  have a:=(@Int.le_natAbs x)
  have b:=(@Int.le_natAbs (-x))
  simp only [Int.natAbs_neg] at b
  omega

private theorem bounded_two (x y : Int) : Bounded (two x y) := by
  obtain ⟨k,a⟩:=bounded_one x
  obtain ⟨s,b⟩:=bounded_one y
  refine ⟨k+s,?_⟩
  intro z h
  simp [two,a z (by omega),b z (by omega)]

/-- No nonempty linear spacetime stencil on cells is an identity on every
    genuine finite Rule 30 seed. A hypothetical identity persists on the
    one-tick advance and on both spatial translates of each input; their
    sum would annihilate the genuine quadratic bonds. -/
theorem cell_faithful (m : Mask) : (∀ u,Bounded u → cells m u=0) ↔ m=∅ := by
  constructor
  · intro h
    by_contra nonzero
    have annih (u : Row) (b : Bounded u) : readMask m u=0 := by
      rw [lift_read,h _ (next_bounded _ b),h _ (slide_bounded _ _ b),h _ b,
        h _ (slide_bounded _ _ b)]
      rfl
    obtain ⟨l,r,_,z⟩:=separation m (Finset.nonempty_iff_ne_empty.mpr nonzero)
    rcases z with z|z|z
    · exact z (annih _ (bounded_one l))
    · exact z (annih _ (bounded_one r))
    · exact z (annih _ (bounded_two l r))
  · rintro rfl u _
    simp [cells,OverlapStencil.read]

private def advance : (Nat×Int) ↪ (Nat×Int) where
  toFun p := (p.1+1,p.2)
  inj' := by intro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h

private def offset (k : Int) : (Nat×Int) ↪ (Nat×Int) where
  toFun p := (p.1,p.2+k)
  inj' := by intro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h

/-- Substitution of the actual quadratic law Q=(T+L)u in a joint stencil. -/
def normalize (a b : Mask) : Mask :=
  a ∆ (b.map advance ∆ b.map (offset (-1)) ∆ b ∆ b.map (offset 1))

theorem normal_form (a b : Mask) (u : Row) :
    cells a u+readMask b u=cells (normalize a b) u := by
  simp only [normalize,cells,OverlapStencil.read_add]
  simp only [OverlapStencil.read,readMask,rhs,Finset.sum_add_distrib,Finset.sum_map,
    advance,offset,sub_eq_add_neg]
  rfl

/-- A joint law linear in cells and genuine source bits holds on every
    finite seed exactly when substitution of the one local field equation
    leaves the zero stencil. In particular allowing a different center-only
    temporal polynomial cannot absorb a surviving spatial cell coefficient. -/
theorem universal_laws (a b : Mask) :
    (∀ u,Bounded u → cells a u+readMask b u=0) ↔ normalize a b=∅ := by
  simpa only [normal_form] using cell_faithful (normalize a b)

end Rule30Submission.OverlapIdeal
