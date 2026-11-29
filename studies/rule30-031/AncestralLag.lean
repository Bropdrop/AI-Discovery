import AncestralRays

namespace Rule30Submission.AncestralLag
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission SourceMemory AncestralComb

def emitted (m t : Nat) (x : Int) := film m t x && film m t (x+1)

/-- Compare the *same two ages* in both evolutions. Changing the initial
    width contributes exactly two pairs of moving emission rays. -/
theorem four_rays (m P t : Nat) (pos : 0<m) (x : Int) :
    xor (xor (Q (t+P) x) (Q t x)) (xor (emitted m (t+P) x) (emitted m t x)) =
      xor (AncestralRays.rays m (t+P) x) (AncestralRays.rays m t x) := by
  rw [←AncestralRays.source m pos (t+P) x,←AncestralRays.source m pos t x]
  simp only [emitted,Bool.xor_comm,Bool.xor_left_comm,Bool.xor_assoc]

/-- On the whole region x+1<t the actual bond differences agree at once
    for every temporal lag and every stripe length. -/
theorem behind (m P t : Nat) (x : Int) (inside : x+1<(t:Int)) :
    xor (emitted m (t+P) x) (emitted m t x)=xor (Q (t+P) x) (Q t x) := by
  simp only [emitted,film,Q,ite_eq_left (show x<(t:Int) by omega),ite_eq_left inside,
    ite_eq_left (show x<((t+P:Nat):Int) by omega),
    ite_eq_left (show x+1<((t+P:Nat):Int) by omega)]

/-- Equality of center discrepancies is exact starting at tick zero. -/
theorem same_center (m P t : Nat) (pos : 0<m) :
    xor (evol (AncestralComb.seed m) (t+P) 0) (evol (AncestralComb.seed m) t 0)=
      xor (cell (t+P) 0) (cell t 0) := by rw [center m pos,center m pos]

/-- A positive-width ancestor also exhibits the persistent-strip obstruction
    for its own temporal discrepancy. The same stationary site witnesses both
    histories for arbitrarily late ages. -/
theorem shared_site (m P : Nat) (pos : 0<P) (L : Int) :
    ∃ x : Int,L≤x ∧ x≤L+P+1 ∧ ∀ T, ∃ t≥T,
      xor (Q (t+P) x) (Q t x)=true ∧
      xor (emitted m (t+P) x) (emitted m t x)=true := by
  obtain ⟨x,lo,hi,fail⟩ := RigidityStrip.fixed_site P pos L
  refine ⟨x,lo,hi,?_⟩
  intro T
  obtain ⟨t,late_,h⟩:=fail (max T (x+2).toNat)
  have inside : x+1<(t:Int) := by omega
  have diff := (by decide : ∀ a b : Bool,a≠b → xor a b=true) _ _ h
  exact ⟨t,by omega,diff,(behind m P t x inside).trans diff⟩

end Rule30Submission.AncestralLag
