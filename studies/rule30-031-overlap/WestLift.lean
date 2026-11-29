import PullbackStrip

namespace Rule30Submission.WestLift
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.PullbackStrip

/-- Depth d represents site −d; the second argument is time. -/
def rebuild (c m : Stream) : Nat→Stream
  | 0 => c
  | 1 => fun t=>xor (c (t+1)) (m t)
  | d+2 => fun t=>xor (rebuild c m (d+1) (t+1))
      (rebuild c m (d+1) t || rebuild c m d t)

def centerOf (v : History) (t : Nat) := v t 0

/-- Coupling at zero and the update at each site −1,...,−L. Site −(L+1)
    supplies a free exterior input, with no further western requirement. -/
def Coupled (L : Nat) (v : History) (west : Nat→Stream) : Prop :=
  (∀t,west 0 t=v t 0) ∧
  (∀t,v (t+1) 0=rule (west 1 t) (v t 0) (v t 1)) ∧
  ∀ d<L,∀ t,west (d+1) (t+1)=rule (west (d+2) t) (west (d+1) t) (west d t)

/-- One reconstruction works at once for every western width, even when
    the given eastern strip is driven by a freely chosen outer signal. -/
theorem lift (v : History) (L : Nat) : Coupled L v (rebuild (centerOf v) (mask v)) := by
  refine ⟨fun _=>rfl,?_,?_⟩
  · intro t
    exact (xor_xor_cancel (v (t+1) 0) (mask v t)).symm
  · intro d _ t
    exact (xor_xor_cancel _ _).symm

theorem required {L : Nat} {v : History} {w : Nat→Stream} (law : Coupled L v w) (d : Nat)
    (room : d≤L+1) (t : Nat) : w d t=rebuild (centerOf v) (mask v) d t := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => exact law.1 t
  | one =>
    change w 1 t=xor (v (t+1) 0) (v t 0 || v t 1)
    rw [law.2.1 t]
    exact rule_left _ _ _
  | more d ih jh =>
    simp only [rebuild]
    rw [←ih (by omega) t,←jh (by omega) t,←jh (by omega) (t+1),law.2.2 d (by omega) t]
    exact rule_left _ _ _

/-- Only L+1 center values and L masked eastern readings can enter the
    reconstructed bit at depth L. The initial reference time may be arbitrary. -/
theorem window (c c' m m' : Stream) (d t : Nat)
    (center : ∀j≤d,c (t+j)=c' (t+j)) (gates : ∀j<d,m (t+j)=m' (t+j)) :
    rebuild c m d t=rebuild c' m' d t := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => simpa only [rebuild,Nat.add_zero] using center 0 (by omega)
  | one =>
    simp only [rebuild,center 1 (by omega)]
    rw [show m t=m' t by simpa only [Nat.add_zero] using gates 0 (by omega)]
  | more d ih jh =>
    have ec (j : Nat) (h : j≤d+1) : c (t+1+j)=c' (t+1+j) := by
      simpa only [Nat.add_assoc] using center (1+j) (by omega)
    have em (j : Nat) (h : j<d+1) : m (t+1+j)=m' (t+1+j) := by
      simpa only [Nat.add_assoc] using gates (1+j) (by omega)
    simp only [rebuild,jh (t+1) ec em,jh t (fun j h=>center j (by omega))
      (fun j h=>gates j (by omega)),ih t (fun j h=>center j (by omega))
      (fun j h=>gates j (by omega))]

/-- The prescribed western ancestor bits lie at depths 1 through L at
    the restart. No condition is imposed on the rest of the initial row. -/
def Admits (L : Nat) (bits : Nat→Bool) (v : History) : Prop :=
  ∃ w,Coupled L v w ∧ ∀ d,0<d → d≤L → w d 0=bits d

theorem admits_iff (L : Nat) (bits : Nat→Bool) (v : History) :
    Admits L bits v ↔ ∀d,0<d → d≤L → rebuild (centerOf v) (mask v) d 0=bits d := by
  constructor
  · rintro ⟨w,law,match_⟩ d pos room
    rw [←required law d (by omega)]
    exact match_ _ pos room
  · exact fun h=>⟨_,lift v L,h⟩

/-- Within one eastern start word of width K≥L, fixing L western ancestor
    bits cannot distinguish any two eastern continuations in the strip graph. -/
theorem common_start (L K : Nat) (inside : L≤K) (bits rho c : Nat→Bool)
    (u v : History) (pu : Path c K u) (pv : Path c K v)
    (su : Starts K rho u) (sv : Starts K rho v) :
    Admits L bits u ↔ Admits L bits v := by
  have start : Starts K (v 0) u := fun j hj cap=>(su j hj cap).trans (sv j hj cap).symm
  have agree (d : Nat) (room : d≤L) : rebuild (centerOf u) (mask u) d 0=
      rebuild (centerOf v) (mask v) d 0 := by
    apply window
    · intro s _
      exact (pu.1 _).trans (pv.1 _).symm
    · intro s small
      have e:=triangle c K u v pu pv start (0+s) 1 (by omega)
      exact congrArg₂ Bool.or ((pu.1 _).trans (pv.1 _).symm) e
  rw [admits_iff,admits_iff]
  exact ⟨fun h d p room=>(agree d room).symm.trans (h d p room),
    fun h d p room=>(agree d room).trans (h d p room)⟩

/-- All eastern paths from the fixed prefix admit the prescribed western
    restart bits, or none do. This conclusion concerns a finite western
    strip with a free outer input. -/
theorem all_or_none (L K : Nat) (inside : L≤K) (bits rho c : Nat→Bool) :
    (∀ v,Path c K v → Starts K rho v → Admits L bits v) ∨
    (∀ v,Path c K v → Starts K rho v → ¬Admits L bits v) := by
  by_cases hit : ∃ v,Path c K v ∧ Starts K rho v ∧ Admits L bits v
  · obtain ⟨u,pu,su,ok⟩:=hit
    exact Or.inl (fun v pv sv=>(common_start L K inside bits rho c u v pu pv su sv).mp ok)
  · exact Or.inr (fun v pv sv ok=>hit ⟨v,pv,sv,ok⟩)

end Rule30Submission.WestLift
