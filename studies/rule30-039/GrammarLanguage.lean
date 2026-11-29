import StripCertLock
import ControlLockTables
import ClockInvariance

namespace Rule30Submission.GrammarLanguage
open GraphLock BlockGrammar
private abbrev Locked (w : List Bool) := Lock (StripClock.edge 5 w) (StripClock.label 5 w)

private theorem swap (a b : List Bool) : Locked (blocks (a++b)) ↔ Locked (blocks (b++a)) := by
  rw [blocks_append,blocks_append]
  exact ClockInvariance.rotate (Strip.letter 5) (Strip.mask 5) (blocks a) (blocks b)

private theorem mixed {bs : List Bool} (a : true∈bs) (b : false∈bs) : Locked (blocks bs) := by
  obtain ⟨p,q,rfl⟩:=List.append_of_mem a
  apply (swap p (true::q)).mpr
  have found : false∈q++p := by
    simp only [List.mem_append,List.mem_cons] at b ⊢
    rcases b with h | h | h
    · exact Or.inr h
    · contradiction
    · exact Or.inl h
  obtain ⟨u,v,cut⟩:=transition (q++p) found
  change Locked (blocks (true::(q++p)))
  rw [cut]
  exact (swap u (true::false::v)).mpr (StripCertLock.anchored (v++u))

private theorem uniform (c : Bool) (bs : List Bool) (same : ∀b∈bs,b=c) :
    blocks bs=ClockMonoid.copies (block c) bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have head:=same b (by simp)
    simp only [blocks,head,List.length_cons,ClockMonoid.copies,ih (fun v hv=>same v (by simp [hv]))]

private theorem single (c : Bool) : Locked (block c) := by
  cases c with
  | true => exact LockTables.locking_00000011
  | false =>
    exact (ClockInvariance.rotate (Strip.letter 5) (Strip.mask 5) (List.replicate 10 false) [true]).mpr
      LockTables.locking_10000000000

/-- Every nonempty concatenation of the two certified generators locks in the
eight-cell strip graph. All free boundary schedules, including those without
a full-line extension, are covered. -/
theorem every_word_locks (bs : List Bool) (nonempty : bs≠[]) :
    GraphLock.Lock (StripClock.edge 5 (blocks bs)) (StripClock.label 5 (blocks bs)) := by
  have pos:=List.length_pos_iff.mpr nonempty
  by_cases a : true∈bs
  · by_cases b : false∈bs
    · exact mixed a b
    · rw [uniform true bs (by intro v hv; cases v <;> simp_all)]
      exact (ClockInvariance.positive_power (Strip.letter 5) (Strip.mask 5) _ _ pos).mpr (single true)
  · rw [uniform false bs (by intro v hv; cases v <;> simp_all)]
    exact (ClockInvariance.positive_power (Strip.letter 5) (Strip.mask 5) _ _ pos).mpr (single false)

end Rule30Submission.GrammarLanguage
