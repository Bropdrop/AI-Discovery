import StripBase
import ClockGraph
import GraphBase

namespace Rule30Submission.StripClock
open Ruliology.CellularAutomata Rule30Jen Rule30StripCertificates

abbrev State (e : Nat) (w : List Bool) := Fin w.length × Strip.Row e

abbrev edge (e : Nat) (w : List Bool) := ClockGraph.Edge (Strip.letter e) w

def label (e : Nat) (w : List Bool) (s : State e w) := Strip.mask e s.2

/-- The concrete phase-state path of the centered singleton after age T. -/
def orbit (e T : Nat) (w : List Bool) (positive : w≠[]) (n : Nat) : State e w :=
  (⟨n%w.length,Nat.mod_lt _ (List.length_pos_iff.mpr positive)⟩,
   Strip.restrict e (cell (T+n)) 0)

theorem orbit_edges (e T : Nat) (w : List Bool) (positive : w≠[])
    (clock : ∀ t,T≤t → cell t 0=w.getD ((t-T)%w.length) false) (i : Nat) :
    edge e w (orbit e T w positive i) (orbit e T w positive (i+1)) := by
  change (i+1)%w.length=(i%w.length+1)%w.length ∧ _
  refine ⟨(Nat.mod_add_mod i w.length 1).symm,?_⟩
  have read_ : cell (T+i) 0 = w[i%w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr positive)) := by
    have q:=clock (T+i) (by omega)
    simpa only [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr positive)), Option.getD_some] using q
  change Strip.letter e (w[i%w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr positive))) (Strip.restrict e (cell (T+i)) 0) (Strip.restrict e (cell (T+(i+1))) 0)
  rw [←read_]
  exact Strip.physical e cell (fun _ _=>rfl) 0 _

theorem orbit_labels (e T : Nat) (w : List Bool) (positive : w≠[]) (i : Nat) :
    label e w (orbit e T w positive i)=Rule30MaskedJen.orCol 0 (T+i) :=
  Strip.physical_mask e _ _

/-- For every width and every transient, locking the phase graph excludes this
entire unrotated clock on the singleton, by the official masked Jen theorem. -/
theorem excludes (e : Nat) (w : List Bool) (positive : w≠[])
    (locks : GraphLock.Lock (edge e w) (label e w)) : ¬EventuallyWord w := by
  intro candidate
  have center:=eventuallyPeriodic_of_word positive candidate
  obtain ⟨T,clock⟩:=candidate
  obtain ⟨B,P,pos,later⟩:=locks (orbit e T w positive) (orbit_edges e T w positive clock)
  apply Rule30MaskedJen.orCol_not_eventuallyPeriodic 0 center
  refine ⟨T+B,P,pos,fun t ht=>?_⟩
  have eq:=later (t-T) (by omega)
  simpa only [orbit_labels,show T+(t-T+P)=t+P by omega,show T+(t-T)=t by omega] using eq

def trim {e f : Nat} (h : e≤f) {w : List Bool} (s : State f w) : State e w :=
  (s.1,Strip.trim h s.2)

theorem trim_edges {e f : Nat} (h : e≤f) {w : List Bool} {s t : State f w}
    (step : edge f w s t) : edge e w (trim h s) (trim h t) :=
  ⟨step.1,Strip.trim_letter h step.2⟩

theorem trim_labels {e f : Nat} (h : e≤f) {w : List Bool} (s : State f w) :
    label e w (trim h s)=label f w s := rfl

/-- A smaller locking strip already suffices at every larger eastern width. -/
theorem locking_mono {e f : Nat} (h : e≤f) (w : List Bool)
    (locked : GraphLock.Lock (edge e w) (label e w)) :
    GraphLock.Lock (edge f w) (label f w) := by
  intro q path
  exact locked (fun i=>trim h (q i)) (fun i=>trim_edges h (path i))

/-- The physical projections agree at every tick, including the absolute age
of the snapshot. -/
theorem orbit_trim {e f : Nat} (h : e≤f) (T : Nat) (w : List Bool) (positive : w≠[]) (i : Nat) :
    trim h (orbit f T w positive i)=orbit e T w positive i := rfl

end Rule30Submission.StripClock
