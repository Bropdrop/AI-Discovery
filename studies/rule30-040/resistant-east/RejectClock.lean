import Ruliology.CellularAutomata.Rule30Jen
import Mathlib.Tactic

namespace Rule30Submission.RejectClock
open Ruliology.CellularAutomata Rule30Jen

private def joinOr : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false,some false => some false
  | _,_ => none

private def tri (a b c : Option Bool) : Option Bool := do
  let l ← a
  let r ← joinOr b c
  return xor l r

private def fits (o : Option Bool) (b : Bool) := o = none ∨ o = some b

private theorem local_sound : ∀ (l c r : Option Bool) (a b d : Bool),
    fits l a → fits c b → fits r d → fits (tri l c r) (rule a b d) := by
  unfold fits
  rintro l c r a b d (rfl|rfl) (rfl|rfl) (rfl|rfl) <;> cases a <;> cases b <;> cases d <;> decide

private def start (W word : Nat) :=
  List.ofFn fun i : Fin W => some (word.testBit i.val)

private def advance (W : Nat) (boundary : Bool) (x : List (Option Bool)) :=
  List.ofFn fun j : Fin W => tri (if j.val=0 then some boundary else x.getD (j.val-1) none)
    (x.getD j.val none) (x.getD (j.val+1) none)

private def enclosure (W word : Nat) (boundary : Nat → Bool) : Nat → List (Option Bool)
  | 0 => start W word
  | t+1 => advance W (boundary t) (enclosure W word boundary t)

private theorem read_ofFn {W : Nat} (f : Fin W → Option Bool) (i : Nat) :
    (List.ofFn f).getD i none = if hi : i<W then f ⟨i,hi⟩ else none := by
  by_cases hi : i<W
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, hi]

/-- Each concrete evolution satisfies every forced reading. The site immediately
outside the observed interval may take arbitrary values independently at every tick. -/
private theorem sound (W word : Nat) (boundary : Nat → Bool) (y : Nat → Nat → Bool)
    (seed : ∀ i, i<W → y 0 i = word.testBit i)
    (step : ∀ t i, i<W → y (t+1) i = rule (if i=0 then boundary t else y t (i-1))
      (y t i) (y t (i+1))) :
    ∀ t i, fits ((enclosure W word boundary t).getD i none) (y t i) := by
  intro t; induction t with
  | zero =>
    intro i
    simp only [enclosure,start,read_ofFn]
    by_cases hi : i<W
    · simp [hi,fits,seed i hi]
    · simp [hi,fits]
  | succ t ih =>
    intro i
    simp only [enclosure,advance,read_ofFn]
    by_cases hi : i<W
    · simp only [dite_eq_left hi,step t i hi]
      apply local_sound _ _ _ _ _ _ _ (ih i) (ih (i+1))
      by_cases hz : i=0
      · simp [hz,fits]
      · simpa [hz] using ih (i-1)
    · simp [hi,fits]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem terminal :
    (enclosure 44 13093530026247 (fun t => decide (t%2=1)) 94).getD 0 none = some true := by
  decide +kernel

/-- From the anchored 44-site row and the white-first alternating center, all
possible exterior input schedules force the first eastern site black at tick 94. -/
theorem forced (y : Nat → Nat → Bool)
    (seed : ∀ i, i < 44 → y 0 i = (13093530026247 : Nat).testBit i)
    (step : ∀ t i, i < 44 → y (t+1) i = rule
      (if i=0 then decide (t%2=1) else y t (i-1)) (y t i) (y t (i+1))) :
    y 94 0 = true := by
  have h := sound 44 13093530026247 _ y seed step 94 0
  rw [terminal] at h
  change some true = (none : Option Bool) ∨ some true = some (y 94 0) at h
  rcases h with impossible | equal
  · contradiction
  · exact (Option.some.inj equal).symm

end Rule30Submission.RejectClock
