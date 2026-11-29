import ClockRotate
import PairedRun

namespace Rule30Submission.ClockWindow
open GraphLock ClockGraph ClockMonoid PairedRun

variable {Q : Type}

private def phaseV (w : List Bool) (hw : 0<w.length) (u : Nat→Q) (t : Nat) : Fin w.length × Q :=
  (⟨t%w.length,Nat.mod_lt _ hw⟩,u t)

/-- Starting at phase zero, a positive-power product witness gives actual
competing closed walks in the phase graph of the original, unrotated word. -/
theorem realize (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (hw : 0<w.length)
    (z : Q) (m : Nat) (bad : conflict A l (copies w m) z) :
    ∃ (s : Fin w.length × Q) (n : Nat) (u v : Nat→Fin w.length × Q),s.1.val=0 ∧
      Loop (Edge A w) s n u ∧ Loop (Edge A w) s n v ∧ ∃ i<n,l (u i).2≠l (v i).2 := by
  rcases bad with ⟨u,v,u0,ue,v0,ve,h,j,i,lt,diff⟩
  let N:=(copies w m).length
  let s : Fin w.length × Q := (⟨0,hw⟩,z)
  have lift (f : Nat→Q) (start : f 0=z) (last_ : f N=z) (edges : follows A (copies w m) f) :
      Loop (Edge A w) s N (phaseV w hw f) := by
    refine ⟨?_,?_,?_⟩
    · simp [phaseV,s,start]
    · have end0 : N%w.length=0 := by simp [N]
      simp [phaseV,s,last_,end0]
    · intro t cap
      exact ⟨(Nat.mod_add_mod t w.length 1).symm,by simpa only [phaseV,copies_at w hw m t cap] using edges t cap⟩
  exact ⟨s,N,phaseV w hw u,phaseV w hw v,rfl,lift u u0 ue h,lift v v0 ve j,i,lt,diff⟩

/-- Every pair of disagreeing phase-zero loops has common length an exact
multiple of the word length and realizes the flagged return for that power. -/
theorem extract (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (hw : 0<w.length)
    (s : Fin w.length × Q) (n : Nat) (u v : Nat→Fin w.length × Q) (s0 : s.1.val=0)
    (a : Loop (Edge A w) s n u) (b : Loop (Edge A w) s n v) (j : Nat) (small : j<n)
    (diff : l (u j).2≠l (v j).2) : fork (word (letter A l) w) := by
  obtain ⟨m,len⟩:=ClockRotate.length_dvd A w a
  have wordlen : (copies w m).length=n := by rw [copies_length,←len]
  have lower (f : Nat→Fin w.length × Q) (e : Loop (Edge A w) s n f) :
      follows A (copies w m) (fun i=>(f i).2) := by
    intro i lt
    have cap : i<n:=by simpa only [wordlen] using lt
    have got := (e.2.2 i cap).2
    have ph:=ClockRotate.phase A w f n e.2.2 i cap.le
    rw [e.1,s0,Nat.zero_add] at ph
    simpa only [copies_at w hw m i lt,ph] using got
  apply (positive_blocks A l w).mpr
  refine ⟨s.2,m,?_,fun i=>(u i).2,fun i=>(v i).2,congrArg Prod.snd a.1,?_,
    congrArg Prod.snd b.1,?_,lower u a,lower v b,j,by omega,diff⟩
  · cases m with
    | zero => simp at len;omega
    | succ k => omega
  · simpa only [wordlen] using congrArg Prod.snd a.2.1
  · simpa only [wordlen] using congrArg Prod.snd b.2.1

end Rule30Submission.ClockWindow
