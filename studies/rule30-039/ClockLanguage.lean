import ClockWindow
import GraphCriterion
import StripBase

namespace Rule30Submission.ClockLanguage
open ClockMonoid PairedRun ClockGraph GraphLock

variable {Q : Type}

/-- The square detects exactly the nonlocking clocks. Returns at nonzero
phases can be moved to phase zero before this criterion is applied. -/
theorem lock_iff [Fintype Q] (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (hw : w≠[]) :
    Lock (Edge A w) (fun s=>l s.2) ↔ ¬fork (word (letter A l) w) := by
  have pos : 0<w.length:=List.length_pos_iff.mpr hw
  rw [criterion,ClockRotate.at_zero]
  constructor
  · intro all_ bad
    obtain ⟨z,n,_,conf⟩:=(positive_blocks A l w).mp bad
    obtain ⟨s,k,u,v,hz,eu,ev,i,cap,ne⟩:=ClockWindow.realize A l w pos z n conf
    exact ne (all_ s k u v hz eu ev i cap)
  · intro good s n u v zero_ a b i cap
    by_contra ne
    exact good (ClockWindow.extract A l w pos s n u v zero_ a b i cap ne)

/-- Regularity of the actual observable-locking language, with the empty
word excluded by convention because it has no periodic phase. -/
theorem regular [Fintype Q] (A : Bool → Rel Q) (l : Q→Bool) :
    Language.IsRegular {w : List Bool | w≠[] ∧ Lock (Edge A w) (fun s=>l s.2)} := by
  have same : ({w : List Bool | w≠[] ∧ Lock (Edge A w) (fun s=>l s.2)} : Language Bool) =
      {w : List Bool | w≠[] ∧ ¬fork (word (letter A l) w)} := by
    ext w
    change (w≠[] ∧ Lock (Edge A w) (fun s=>l s.2)) ↔ (w≠[] ∧ ¬fork (word (letter A l) w))
    exact ⟨fun a=>⟨a.1,(lock_iff A l w a.1).mp a.2⟩,fun a=>⟨a.1,(lock_iff A l w a.1).mpr a.2⟩⟩
  rw [same]
  exact language_regular A l

/-- The result specializes at every width to Rule 30's exact strip, all
updates imposed, with one western cell and e+1 eastern cells. -/
theorem strip_regular (e : Nat) : Language.IsRegular
    {w : List Bool | w≠[] ∧ Lock (Edge (Strip.letter e) w) (fun s=>Strip.mask e s.2)} :=
  regular (Strip.letter e) (Strip.mask e)

/-- Explicit positive-power witness criterion on a genuine finite strip. -/
theorem strip_nonlocking (e : Nat) (w : List Bool) (hw : w≠[]) :
    ¬Lock (Edge (Strip.letter e) w) (fun s=>Strip.mask e s.2) ↔
    ∃ (s : Strip.Row e) (n : Nat),0<n ∧
      power (word (letter (Strip.letter e) (Strip.mask e)) w) n (s,s,false) (s,s,true) := by
  rw [lock_iff _ _ w hw,not_not];rfl

end Rule30Submission.ClockLanguage
