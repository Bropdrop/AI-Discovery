import R031

namespace Rule30Submission.PullbackStrip
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Stream := Nat→Bool
abbrev History := Nat→Nat→Bool

/-- Sites 1 through K update. Site 0 is the prescribed drive. Site K+1
    is an arbitrary new input at every tick. Values farther east are unused. -/
def Path (c : Stream) (K : Nat) (v : History) : Prop :=
  (∀ t,v t 0=c t) ∧ ∀ t j,j<K → v (t+1) (j+1)=rule (v t j) (v t (j+1)) (v t (j+2))

/-- Only the positive sites of the initial strip are prescribed. -/
def Starts (K : Nat) (row : Nat→Bool) (v : History) : Prop :=
  ∀ j,0<j → j≤K → v 0 j=row j

def mask (v : History) (t : Nat) := v t 0 || v t 1

/-- The observed mask of every admissible path must have the requested
    property. Width is positive in the forcing theorems, so site 1 is in-strip. -/
def Forces (good : Stream→Prop) (c : Stream) (K : Nat) (row : Nat→Bool) : Prop :=
  ∀ v,Path c K v → Starts K row v → good (mask v)

/-- Agreement on the starting strip and on the drive survives in the
    triangular causal interior, for arbitrary independently chosen exterior inputs. -/
theorem triangle (c : Stream) (K : Nat) (u v : History)
    (pu : Path c K u) (pv : Path c K v) (initial : Starts K (v 0) u)
    (h j : Nat) (inside : h+j≤K) : u h j=v h j := by
  induction h generalizing j with
  | zero =>
    cases j with
    | zero => exact (pu.1 0).trans (pv.1 0).symm
    | succ j => exact initial _ (by omega) (by omega)
  | succ h ih =>
    cases j with
    | zero => exact (pu.1 _).trans (pv.1 _).symm
    | succ j =>
      rw [pu.2 h j (by omega),pv.2 h j (by omega),ih j (by omega),
        ih (j+1) (by omega),ih (j+2) (by omega)]

/-- Each continuation of a wider path restricts to a path on the smaller
    strip. At the new right edge its old next site supplies the free input. -/
theorem restrict (c : Stream) (K k h : Nat) (inside : k≤K) (v : History)
    (p : Path c K v) : Path (fun t=>c (h+t)) k (fun t=>v (h+t)) := by
  refine ⟨fun t=>p.1 (h+t),fun t j small=>?_⟩
  simpa only [Nat.add_assoc] using p.2 (h+t) j (by omega)

/-- A later finite-width certificate pulls back to a wider certificate at the
    initial age. The tested property must survive restoring a finite prefix. -/
theorem pullback (good : Stream→Prop) (c : Stream) (w : History) (k h : Nat)
    (_observed : 0<k) (actual : Path c (k+h) w)
    (restore : ∀ f : Stream,good (fun t=>f (h+t)) → good f)
    (later : Forces good (fun t=>c (h+t)) k (w h)) :
    Forces good c (k+h) (w 0) := by
  intro u path start
  apply restore (mask u)
  apply later (fun t=>u (h+t)) (restrict c _ _ h (by omega) u path)
  intro j pos small
  change u (h+0) j=w h j
  exact triangle _ _ _ _ path actual start h j (by omega)

private theorem restore_period (h : Nat) (f : Stream)
    (hp : EventuallyPeriodic (fun t=>f (h+t))) : EventuallyPeriodic f := by
  obtain ⟨T,P,positive,period⟩:=hp
  refine ⟨h+T,P,positive,?_⟩
  intro t late_
  have e:=period (t-h) (by omega)
  simpa only [show h+(t-h+P)=t+P by omega,show h+(t-h)=t by omega] using e

/-- Waiting for a future finite forcing strip is equivalent to existence of a
    finite forcing strip at the onset. Each path may have its own period and
    transient. The reference history must be admissible at every finite width. -/
theorem waiting_iff (c : Stream) (w : History) (actual : ∀ K,Path c K w) :
    (∃ h k : Nat,0<k ∧ Forces EventuallyPeriodic (fun t=>c (h+t)) k (w h)) ↔
    ∃ K : Nat,0<K ∧ Forces EventuallyPeriodic c K (w 0) := by
  constructor
  · rintro ⟨h,k,positive,force⟩
    exact ⟨k+h,by omega,pullback _ _ _ _ _ positive (actual _) (restore_period h) force⟩
  · rintro ⟨K,positive,force⟩
    exact ⟨0,K,positive,by simpa only [Nat.zero_add] using force⟩

/-- The reference-path hypothesis holds on the eastern half of every genuine
    evolution, measured from any physical site and any age. -/
theorem genuine (v : Int→Bool) (A : Nat) (i : Int) (K : Nat) :
    Path (fun t=>evol v (A+t) i) K (fun t j=>evol v (A+t) (i+j)) := by
  refine ⟨fun t=>by simp,fun t j _=>?_⟩
  change evol v (A+(t+1)) (i+((j+1:Nat):Int))=_
  rw [show A+(t+1)=A+t+1 by omega,evol,
    show i+((j+1:Nat):Int)-1=i+j by omega,
    show i+((j+1:Nat):Int)+1=i+((j+2:Nat):Int) by omega]

end Rule30Submission.PullbackStrip
