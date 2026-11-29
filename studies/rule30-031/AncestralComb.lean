import R030
import Rule30Equivalents.TransformsSeeds

namespace Rule30Submission.AncestralComb
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory

def evenSite (x : Int) := decide (x%2=0)

/-- A static checkerboard segment between the singleton and a black advancing cap. -/
def film (m t : Nat) (x : Int) :=
  if x<t then cell t x else if x<t+m then evenSite x else decide (x=t+m)

-- The spacetime and trace identities are the official kit's catalogue entry 21.
abbrev seed := Rule30Equivalents.TransformsSeeds.stripeSeed

theorem exact (m : Nat) (_ : 0<m) (t : Nat) (x : Int) : evol (seed m) t x=film m t x :=
  Rule30Equivalents.TransformsSeeds.evol_stripeSeed m t x

theorem update (m : Nat) (hm : 0<m) (t : Nat) (x : Int) :
    film m (t+1) x=rule (film m t (x-1)) (film m t x) (film m t (x+1)) := by
  rw [←exact m hm,←exact m hm,←exact m hm,←exact m hm]
  rfl

theorem center (m : Nat) (_ : 0<m) (t : Nat) : evol (seed m) t 0=cell t 0 :=
  Rule30Equivalents.TransformsSeeds.stripeSeed_center m t

theorem leftmost (m : Nat) (hm : 0<m) :
    seed m 0=true ∧ (∀ x<0, seed m x=false) ∧ seed m m=true ∧ (∀ x>(m:Int), seed m x=false) := by
  unfold seed Rule30Equivalents.TransformsSeeds.stripeSeed
  refine ⟨by simp [hm],?_,by simp,?_⟩
  · intro x h; simp [show ¬0≤x by omega,show x≠m by omega]
  · intro x h; simp [show ¬x<m by omega,show x≠m by omega]

/-- If the singleton center were periodic, no spatial shift of a member of
    this family could give a second observer of that trace, even after an
    arbitrary temporal alignment and an arbitrary exception prefix. -/
theorem unique_observer (m : Nat) (hm : 0<m) (x : Int) (d e S : Nat)
    (period : EventuallyPeriodic (fun t=>cell t 0))
    (alias_ : ∀ t≥S, evol (seed m) (t+d) x=cell (t+e) 0) : x=0 := by
  apply Rule30Jen.periodic_column_unique x 0 _ period
  obtain ⟨T,P,hp,per⟩:=period
  refine ⟨T+S+d+x.natAbs+1,P,hp,?_⟩
  intro t late
  have compare (j : Nat) (after : T+S+d+x.natAbs+1≤j) :
      cell j x=cell (j-d+e) 0 := by
    have a:=alias_ (j-d) (by omega)
    rw [show j-d+d=j by omega,exact m hm,film,ite_eq_left (show x<(j:Int) by omega)] at a
    exact a
  change cell (t+P) x=cell t x
  change ∀ t≥T, cell (t+P) 0=cell t 0 at per
  rw [compare _ (by omega), compare t late,show t+P-d+e=t-d+e+P by omega,per _ (by omega)]

end Rule30Submission.AncestralComb
