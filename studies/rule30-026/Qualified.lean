import Interior
import PeriodEcho
import Pivot

namespace Rule30Submission.Qualified
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.Diamond Rule30Submission.Scale Rule30Submission.PeriodEcho
open Rule30Submission.SourceMemory Rule30Submission.Joined Rule30Submission.Interior

-- The product of successive doubling operators, applicable to the full source field at any age.
def doubleRead (d : Nat) (z : Nat → Field) (t : Nat) (x : Int) :=
  xor (echo d (fun a => z a x) t) (xor (z t (x-d)) (z t (x+d)))

theorem four_eight (d : Nat) :
    bonds (4*d)=doubleRead (2*d) (doubleRead d (bonds d)) ∧
    bonds (8*d)=doubleRead (4*d) (doubleRead (2*d) (doubleRead d (bonds d))) := by
  have f (a : Nat) : bonds (2*a)=doubleRead a (bonds a) := funext fun t => funext fun x =>
    double_bonds a t x
  have four : bonds (4*d)=doubleRead (2*d) (doubleRead d (bonds d)) := by
    rw [show 4*d=2*(2*d) by omega,f (2*d),f d]
  exact ⟨four,by rw [show 8*d=2*(4*d) by omega,f (4*d),four]⟩

-- Only a disagreement is sufficient; no inference from a spatially nonzero correction.
theorem required_core (P : Nat) (hp : 0<P) :
    ∃ K, 0<K ∧ 256∣K ∧ ∀ d, 256≤d → K∣d → ∀ T, T≤18+d →
      (∀ t≥T, cell (t+P) 0=cell t 0) →
        response (core (18+d)) d (18+d) 0=seam (d-2) (18+d) := by
  obtain ⟨K,pos,factor,kill⟩ := tail_multiples P hp
  refine ⟨K,pos,factor,?_⟩
  intro d large mult T late_ per
  have div := dvd_trans factor mult
  have a := Rule30Submission.Pivot.asymmetry d large div
  have h : ends d (18+d) 0=true := by simpa only [ends,zero_sub,zero_add] using a
  have eqn := telescope d (18+d) 0
  rw [kill d mult (fun t => cell t 0) T per _ late_,h,corner_core d large div] at eqn
  exact (by decide : ∀ a b : Bool, false=xor true (xor (!a) b) → b=a) _ _ eqn

end Rule30Submission.Qualified
