import CofinalChecks

namespace Rule30Submission.CofinalBridge
open Rule30Submission.CofinalTable Rule30Submission.CofinalModel
open Rule30Submission.TrappedMorse (update walk)
open Rule30Submission.WidthNineteen (row19 witness trace)
open Rule30Submission.GapMorse (tm)
open Rule30Submission.SampleSchedule (tile gate)

private theorem sound (i : Nat) (hi : i<3336) :
    (i=0 ∨ code (i-1)<code i) ∧ cost i ≤ 41 ∧ policy i < 4 ∧
    (if i=goalIndex then cost i=0 else cost (succ i (policy i)) < cost i) ∧
    (if i=entryIndex then startDist i=0 else
      prev i<3336 ∧ via i<4 ∧ succ (prev i) (via i)=i ∧ startDist (prev i)<startDist i) ∧
    ∀ c : Fin 4, succ i c < 3336 ∧ Rule30Submission.FastTick.double (code i) c = code (succ i c) := by
  have ok := Rule30Submission.CofinalChecks.all_groups ⟨i/32,by omega⟩
  have v := List.all_eq_true.mp ok (i%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [show 32*(i/32)+i%32=i by omega,show ¬3336 ≤ i by omega,decide_false,Bool.false_or,valid,decide_eq_true_eq] at v
  exact v

private theorem entry_code : code entryIndex=311559 := by decide +kernel
private theorem goal_code : code goalIndex=5527 := by decide +kernel

/-- The finite commands are the four pairs of consecutive exterior bits. -/
def run (row : List Bool) (word : List (Fin 4)) : List Bool :=
  word.foldl (fun s c => update s c.val) row

private theorem next (i : Nat) (hi : i<3336) (c : Fin 4) :
    succ i c < 3336 ∧ update (row19 (code i)) c = row19 (code (succ i c)) := by
  let h := (sound i hi).2.2.2.2.2 c
  exact ⟨h.1,(Rule30Submission.FastTick.correct _ _).trans (congrArg row19 h.2)⟩

private theorem reachable_index (p : List (Fin 4)) (i : Nat) (hi : i<3336) :
    ∃ j < 3336, run (row19 (code i)) p = row19 (code j) := by
  induction p generalizing i with
  | nil => exact ⟨i,hi,rfl⟩
  | cons c rest ih =>
    change ∃ j < 3336, run (update (row19 (code i)) c.val) rest = row19 (code j)
    obtain ⟨h,e⟩ := next i hi c
    rw [e]; exact ih _ h

private theorem route_out (n i : Nat) (hi : i<3336) (hn : cost i=n) :
    ∃ w : List (Fin 4), w.length ≤ n ∧ run (row19 (code i)) w = row19 5527 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases done : i=goalIndex
    · subst i
      exact ⟨[],by simp,congrArg row19 goal_code⟩
    · have data := sound i hi
      let c : Fin 4 := ⟨policy i,data.2.2.1⟩
      obtain ⟨hj,edge⟩ := next i hi c
      have less : cost (succ i c)<n := by simpa [done,c,hn] using data.2.2.2.1
      obtain ⟨rest,le,finish⟩ := ih _ less _ hj rfl
      refine ⟨c::rest, by simp only [List.length_cons]; omega,?_⟩
      change run (update (row19 (code i)) c.val) rest = _
      rw [edge,finish]

private theorem route_in (n i : Nat) (hi : i<3336) (hn : startDist i=n) :
    ∃ p, run (row19 311559) p = row19 (code i) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases base : i=entryIndex
    · subst i
      exact ⟨[],congrArg row19 entry_code.symm⟩
    · have incoming := (sound i hi).2.2.2.2.1
      rw [if_neg base] at incoming
      obtain ⟨hp,hc,hnext,hless⟩ := incoming
      let c : Fin 4 := ⟨via i,hc⟩
      obtain ⟨word,arrive⟩ := ih _ (by simpa [hn] using hless) _ hp rfl
      refine ⟨word++[c],?_⟩
      have edge := (next (prev i) hp c).2
      change update _ _ = row19 (code (succ (prev i) (via i))) at edge
      rw [hnext] at edge
      simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,←arrive] using edge

/-- Characterization of the reachable strip rows by the generated table.
Every entry has a checked path from the actual initial window. -/
theorem reachable_iff (v : List Bool) :
    (∃ p, run (row19 311559) p=v) ↔ ∃ i < 3336, row19 (code i)=v := by
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨i,h,e⟩ := reachable_index p entryIndex (by decide)
    rw [entry_code] at e
    exact ⟨i,h,e.symm⟩
  · rintro ⟨i,h,rfl⟩
    exact route_in _ i h rfl

private theorem ordered (j : Nat) (hj : j<3336) : ∀ i<j, code i<code j := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro i hi
    have last : code j<code (j+1) := by
      have := (sound (j+1) hj).1
      simpa using this
    by_cases eq : i=j
    · simpa only [eq] using last
    · exact (ih (by omega) i (by omega)).trans last

private theorem extSeg (k : Nat) (f g : Nat → Bool)
    (eq : Ruliology.CellularAutomata.Rule30StripCertificates.seg f k =
          Ruliology.CellularAutomata.Rule30StripCertificates.seg g k) :
    ∀ j<k, f j = g j := by
  induction k generalizing f g with
  | zero => omega
  | succ k ih =>
    change f 0 :: _ = g 0 :: _ at eq
    obtain ⟨head,tail⟩ := List.cons.inj eq
    intro j hj
    cases j with
    | zero => exact head
    | succ j => exact ih (fun i => f (i+1)) (fun i => g (i+1)) tail j (by omega)

/-- Distinct table indices are distinct 19-cell rows. Together with
reachable_iff this certifies that the reachable graph has exactly 3336 states. -/
theorem distinct_vertices : Function.Injective (fun i : Fin 3336 => row19 (code i)) := by
  intro a b eq
  have bits := extSeg 19 _ _ eq
  have bounds (i : Nat) : code i < 2^19 := Nat.mod_lt _ (by decide)
  have same : code a = code b := Nat.eq_of_testBit_eq fun j => by
    by_cases low : j<19
    · exact bits j low
    · have h (i : Nat) : (code i).testBit j = false := by
        have x := Nat.testBit_mod_two_pow (code i) 19 j
        rw [Nat.mod_eq_of_lt (bounds i)] at x
        simpa [low] using x
      rw [h,h]
  apply Fin.ext
  by_contra! diff
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact (ordered b b.isLt a lt).ne same
  · exact (ordered a a.isLt b gt).ne same.symm

/-- From the coding anchor, the shifted single boundary schedule has precisely
the resistant gate trace, with no further startup ticks. -/
private theorem anchor_gate (t : Nat) :
    (walk (row19 5527) (fun q => Rule30Submission.WidthNineteen.commands witness tm (26+q)) t).headD false = gate t := by
  have matchRow (n : Nat) : walk (row19 5527) (fun q => Rule30Submission.WidthNineteen.commands witness tm (26+q)) n =
      trace witness tm (26+n) := by
    induction n with
    | zero => decide +kernel
    | succ n ih => change update _ _ = update _ _; rw [ih]; rfl
  rw [matchRow]
  exact Rule30Submission.WidthNineteen.width19_control.2.2 t

/-- After every finite exterior-input history from the genuine tick-293
entry, a single bridge of at most 41 double steps starts the entire infinite
counterword. Both true eastern bits are updated at every interior site up to
19; the only selectable data are the two successive column-20 bits. -/
theorem after_every_prefix (p : List (Fin 4)) :
    ∃ w : List (Fin 4), w.length ≤ 41 ∧
      ∀ t, (walk (run (row19 311559) (p++w))
        (fun q => Rule30Submission.WidthNineteen.commands witness tm (26+q)) t).headD false = gate t := by
  obtain ⟨i,hi,id⟩ := (reachable_iff (run (row19 311559) p)).1 ⟨p,rfl⟩
  obtain ⟨w,le,finish⟩ := route_out (cost i) i hi rfl
  refine ⟨w,le.trans (sound i hi).2.1,?_⟩
  have e : run (row19 311559) (p++w) = row19 5527 := by
    change (p++w).foldl _ _ = _
    rw [List.foldl_append]
    change run (run (row19 311559) p) w = _
    rw [←id,finish]
  intro t; rw [e]; exact anchor_gate t

end Rule30Submission.CofinalBridge
