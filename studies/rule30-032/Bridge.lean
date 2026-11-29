import PullbackStrip
import LimitPair

namespace Rule30Submission.Bridge
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.PullbackStrip

/-- A driven, open eastern strip connects two fixed positive prefixes in h
ticks. The external bit at its far edge can be chosen freely at every tick. -/
def StripBridge (c a b : Stream) (K h : Nat) : Prop :=
  ∃ v : History, Path c K v ∧ Starts K a v ∧ ∀ j, 0<j → j≤K → v h j=b j

/-- A genuine bi-infinite spatial configuration connects both complete eastern
rays. Its center follows the same prescribed drive at every nonnegative age. -/
def FullBridge (c a b : Stream) (h : Nat) : Prop :=
  ∃ x : Int→Bool, (∀ j : Nat, 0<j → x j=a j) ∧
    (∀ t, evol x t 0=c t) ∧ (∀ j : Nat, 0<j → evol x h j=b j)

private theorem path (x : Int→Bool) (c : Stream) (clock : ∀ t, evol x t 0=c t) (K : Nat) :
    Path c K (fun t j=>evol x t j) := by
  have phys := PullbackStrip.genuine x 0 0 K
  simpa only [Nat.zero_add,Int.zero_add,clock] using phys

/-- One genuine full-space realization of an arbitrary temporal drive and
initial eastern ray, from the official left-permutive realization theorem. -/
private theorem start (c a : Stream) :
    ∃ x : Int→Bool, (∀ j : Nat, 0<j → x j=a j) ∧ ∀ t, evol x t 0=c t := by
  let east : Int→Bool := fun i=>a i.toNat
  obtain ⟨initial,clock⟩ := realize east c
  exact ⟨conf east c,fun j pos => by simpa [east] using initial j (by omega),clock⟩

/-- A disagreement at site j of the genuine evolution rules out all open
strip bridges of width at least h+j and duration h. -/
theorem rejects (c a b : Stream) (x : Int→Bool) (initial : ∀ j : Nat,0<j → x j=a j)
    (clock : ∀ t,evol x t 0=c t) (h j K : Nat) (pos : 0<j) (room : j+h≤K)
    (off : evol x h j ≠ b j) : ¬ StripBridge c a b K h := by
  rintro ⟨v,pv,begin_,end_⟩
  have same : Starts K (fun i : Nat=>evol x 0 i) v :=
    fun i hi fit => (begin_ i hi fit).trans (initial i hi).symm
  have eq := PullbackStrip.triangle c K v (fun t i=>evol x t i) pv (path x c clock K) same h j (by omega)
  exact off (eq.symm.trans (end_ j pos (by omega)))

/-- If all allowed durations fail for the two full rays, a common finite
width rejects all those durations for every choice of external strip input. -/
theorem finite_obstruction (c a b : Stream) (times : Finset Nat)
    (no : ∀ h∈times, ¬ FullBridge c a b h) :
    ∃ K, ∀ L≥K, ∀ h∈times, ¬ StripBridge c a b L h := by
  classical
  obtain ⟨x,initial,clock⟩ := start c a
  have misses (t : ↥times) : ∃ j : Nat, 0<j ∧ evol x t.val j ≠ b j := by
    by_contra! matches_
    exact no t.val t.property ⟨x,initial,clock,matches_⟩
  choose site positive off using misses
  let cap := Finset.univ.sup (fun t : ↥times => site t+t.val)
  refine ⟨cap,?_⟩
  intro L big h ht
  let t : ↥times := ⟨h,ht⟩
  have enough : site t+t.val≤cap := Finset.le_sup (f:=fun z : ↥times => site z+z.val)
    (Finset.mem_univ t)
  exact rejects c a b x initial clock h (site t) L (positive t) (enough.trans big) (off t)

/-- For a common finite set of admissible durations, bridge existence on
every finite open strip is equivalent to a genuine full-half bridge of one
of those same durations. No consistency of the finite-strip witnesses is
assumed. No finite support is asserted for the full spatial configuration. -/
theorem all_widths (c a b : Stream) (times : Finset Nat) :
    (∀ K, ∃ h∈times, StripBridge c a b K h) ↔ ∃ h∈times, FullBridge c a b h := by
  constructor
  · intro all_
    by_contra! none
    obtain ⟨K,blocked⟩ := finite_obstruction c a b times none
    obtain ⟨h,in_,bridge⟩ := all_ K
    exact blocked K (by omega) h in_ bridge
  · rintro ⟨h,in_,x,initial,clock,end_⟩ K
    exact ⟨h,in_,fun t j=>evol x t j,path x c clock K,
      fun j pos _=>initial j pos,fun j pos _=>end_ j pos⟩

/-- The bridge occurs on any prescribed genuine realization of the starting
ray and driver. Its farther western bits are not additional choices. -/
theorem on_realization (c a b : Stream) (times : Finset Nat) (x : Int→Bool)
    (initial : ∀ j : Nat,0<j → x j=a j) (clock : ∀ t,evol x t 0=c t)
    (bridges : ∀ K, ∃ h∈times, StripBridge c a b K h) :
    ∃ h∈times, ∀ j : Nat,0<j → evol x h j=b j := by
  obtain ⟨h,ht,y,initialY,clockY,end_⟩ := (all_widths c a b times).mp bridges
  have east : ∀ p : Int,1≤p → x p=y p := by
    intro p pos
    have l:=initial p.toNat (by omega)
    have r:=initialY p.toNat (by omega)
    simpa only [Int.toNat_of_nonneg (show 0≤p by omega)] using l.trans r.symm
  exact ⟨h,ht,fun j pos => (right_agree east (fun t => (clock t).trans (clockY t).symm)
    h j (by omega)).trans (end_ j pos)⟩

/-- In particular the specified limiting spacetime itself reaches the full
target ray when all finite bridges have a common finite set of durations. -/
theorem on_limit {N P : Nat} (pos : 0<P) (period : ∀ t≥N,cell (t+P) 0=cell t 0)
    {u : LimitPair.World} (actual : LimitPair.Sampled N P u) (target : Stream)
    (times : Finset Nat)
    (bridges : ∀ K, ∃ h∈times, StripBridge (fun t=>cell (N+t) 0)
      (fun j => u (0,(j:Int))) target K h) :
    ∃ h∈times, ∀ j : Nat,0<j → u ((h:Int),(j:Int))=target j := by
  let x (j : Int) := u (0,j)
  have run (t : Nat) (j : Int) : evol x t j = u ((t:Int),j) := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih =>
      rw [evol,ih,ih,ih,Nat.cast_succ,LimitPair.dynamics pos actual (t:Int) j]
  have clock (t : Nat) : evol x t 0=cell (N+t) 0 :=
    (run t 0).trans ((LimitPair.center pos period actual).2 t)
  obtain ⟨h,ht,end_⟩ := on_realization _ _ target times x (fun _ _=>rfl) clock bridges
  exact ⟨h,ht,fun j pos_ => (run h j).symm.trans (end_ j pos_)⟩

end Rule30Submission.Bridge
