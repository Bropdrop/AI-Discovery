import StripClock
import R031Fork
import GraphBase

namespace Rule30Submission.StripRecurrent
open Ruliology.CellularAutomata Rule30Jen Rule30StripCertificates
open Rule30Submission.StripClock Rule30Submission.RecurrentComponent

/-- Read one actual segment starting at a and then restart at that same age.
Only the order of the two traversals is synthetic, not any constituent edge. -/
def resetAt {V : Type} (q : Nat→V) (a m i : Nat) := if i<m then q (a+i) else q (a+(i-m))

private theorem pieces {V : Type} (q : Nat→V) (E : V→V→Prop) (a m n : Nat)
    (first : q (a+m)=q a) (second : q (a+n)=q a)
    (path : ∀ i,a≤ i → E (q i) (q (i+1))) :
    GraphLock.Loop E (q a) (m+n) (resetAt q a m) := by
  refine ⟨by simp [resetAt],?_,?_⟩
  · simpa [resetAt,show ¬m+n<m by omega] using second
  · intro i _
    by_cases h : i+1<m
    · simpa [resetAt,h,show i<m by omega,Nat.add_assoc] using path (a+i) (by omega)
    · by_cases small : i<m
      · have eq:i+1=m:=by omega
        have step:=path (a+i) (by omega)
        rw [Nat.add_assoc,eq,first] at step
        simpa [resetAt,small,h,eq] using step
      · simpa [resetAt,small,h,show i+1-m=i-m+1 by omega,Nat.add_assoc] using
          path (a+(i-m)) (by omega)

/-- A strengthened local form at EVERY cofinal vertex. Two genuine return
segments based at a common arbitrarily late visit, taken in opposite orders,
are equal-length loops differing in their observable. Every edge of these
loops recurs arbitrarily late in the original physical history. -/
theorem switched_returns {V : Type} [Fintype V] (q : Nat→V) (obs : V→Bool)
    (aper : ¬EventuallyPeriodic (fun i=>obs (q i))) (x : V) (freq : Cofinal q x) (H : Nat) :
    ∃ a m n i : Nat, H≤a ∧ q a=x ∧ 0<m ∧ m<n ∧
      q (a+m)=x ∧ q (a+n)=x ∧ i<m+n ∧
      GraphLock.Loop (Live q) x (m+n) (resetAt q a m) ∧
      GraphLock.Loop (Live q) x (m+n) (resetAt q a n) ∧
      obs (resetAt q a m i)≠obs (resetAt q a n i) := by
  obtain ⟨A,_,steps,_⟩:= exact_tail q
  obtain ⟨a,hA,hit⟩:=freq (max A H)
  obtain ⟨b,hb,bhit⟩:=freq (a+1)
  let m:=b-a
  have pos:0<m:=by dsimp [m];omega
  have back:q (a+m)=q a := by rw [show a+m=b by dsimp [m];omega,bhit,hit]
  have mismatch : ∃ t, a≤t ∧ obs (q (t+m))≠obs (q t) := by
    by_contra! h
    exact aper ⟨a,m,pos,h⟩
  obtain ⟨t,ht,diff⟩:=mismatch
  obtain ⟨c,hc,chit⟩:=freq (t+m+1)
  let n:=c-a
  have nback:q (a+n)=q a := by rw [show a+n=c by dsimp [n];omega,chit,hit]
  let i:=t-a+m
  have it:m≤ i ∧ i<n := by dsimp [i,n];omega
  have ready:(∀ l,a≤l → Live q (q l) (q (l+1))) := fun l hl=>steps _ (by omega)
  refine ⟨a,m,n,i,by omega,hit,pos,by omega,back.trans hit,nback.trans hit,by omega,?_,?_,?_⟩
  · exact hit ▸ pieces q _ a m n back nback ready
  · rw [Nat.add_comm m n]
    exact hit ▸ pieces q _ a n m nback back ready
  · simpa only [resetAt,ite_eq_right (show ¬i<m by omega),ite_eq_left it.2,
      show a+(i-m)=t by dsimp [i];omega,show a+i=t+m by dsimp [i];omega] using diff.symm

/-- For the actual orbit the late cofinal vertices form a component already
in the graph containing only edges the actual singleton takes cofinally. -/
theorem actual_scc (e T : Nat) (w : List Bool) (nonempty : w≠[])
    (clock : ∀ t,T≤t → cell t 0=w.getD ((t-T)%w.length) false) :
    let q:=orbit e T w nonempty
    ∃ A,Cofinal q (q A) ∧ (∀ t,A≤t → Live q (q t) (q (t+1))) ∧
      (∀ x,Cofinal q x ↔ Mutual (Live q) (q A) x) ∧
      ∀ x y, Live q x y → edge e w x y := by
  dsimp only
  let q:=orbit e T w nonempty
  obtain ⟨A,hit,steps,cc⟩:=exact_tail q
  refine ⟨A,hit,steps,cc,fun x y live=>?_⟩
  obtain ⟨t,_,eq⟩:=live 0
  have ex : q t=x:=congrArg Prod.fst eq
  have ey : q (t+1)=y:=congrArg Prod.snd eq
  exact ex ▸ ey ▸ orbit_edges e T w nonempty clock t

/-- Under the proposed clock, each vertex of the actual cofinal component
supports output disagreement. The same two physical segments work at EVERY
smaller eastern width at the same ages, and both loops stay on cofinal edges. -/
theorem compatible_forks (f T : Nat) (w : List Bool) (nonempty : w≠[])
    (clock : ∀ t,T≤t → cell t 0=w.getD ((t-T)%w.length) false)
    (x : State f w) (freq : Cofinal (orbit f T w nonempty) x) (H : Nat) :
    ∃ a m n i : Nat, H≤a ∧ 0<m ∧ m<n ∧ i<m+n ∧
      ∀ e (le : e≤f),let q:=orbit e T w nonempty; let y:=trim le x
      q a=y ∧ q (a+m)=y ∧ q (a+n)=y ∧
      GraphLock.Loop (Live q) y (m+n) (resetAt q a m) ∧
      GraphLock.Loop (Live q) y (m+n) (resetAt q a n) ∧
      label e w (resetAt q a m i)≠label e w (resetAt q a n i) := by
  let q:=orbit f T w nonempty
  have per:=eventuallyPeriodic_of_word nonempty ⟨T,clock⟩
  have aper : ¬EventuallyPeriodic (fun i=>label f w (q i)) := by
    rintro ⟨B,P,pos,later⟩
    apply Rule30MaskedJen.orCol_not_eventuallyPeriodic 0 per
    refine ⟨T+B,P,pos,fun t ht=>?_⟩
    have eq:=later (t-T) (by omega)
    simpa only [q,orbit_labels,show T+(t-T+P)=t+P by omega,show T+(t-T)=t by omega] using eq
  obtain ⟨a,m,n,i,late,base,pos,nlen,atM,atN,small,left,right,bad⟩:=switched_returns q _ aper x freq H
  refine ⟨a,m,n,i,late,pos,nlen,small,?_⟩
  intro e le
  let proj : State f w→State e w:= trim le
  let v:=orbit e T w nonempty
  have push (j : Nat) : proj (q j)=v j:=rfl
  have move (s t : State f w) (l : Live q s t) : Live v (proj s) (proj t) := by
    intro K
    obtain ⟨j,late,eq⟩:=l K
    exact ⟨j,late,congrArg (fun p : State f w × State f w => (proj p.1,proj p.2)) eq⟩
  have cut (l j : Nat) : proj (resetAt q a l j)=resetAt v a l j := by simp only [resetAt];split <;> rfl
  have loop (l : Nat) (old : GraphLock.Loop (Live q) x (m+n) (resetAt q a l)) :
      GraphLock.Loop (Live v) (proj x) (m+n) (resetAt v a l) := by
    refine ⟨(cut _ _).symm.trans (congrArg proj old.1),
      (cut _ _).symm.trans (congrArg proj old.2.1),?_⟩
    intro j cap
    simpa only [cut] using move _ _ (old.2.2 j cap)
  exact ⟨congrArg proj base,congrArg proj atM,congrArg proj atN,loop m left,loop n right,fun h=>bad
    (by change label e w (proj _) = label e w (proj _); simpa only [cut] using h)⟩

/-- Exact projections of actual cofinal states and cofinally traversed edges. -/
theorem recurrent_projection {e f : Nat} (h : e≤f) (T : Nat) (w : List Bool) (nonempty : w≠[]) :
    let q:=orbit f T w nonempty; let v:=orbit e T w nonempty
    (∀ y,Cofinal v y ↔ ∃ x,Cofinal q x ∧ trim h x=y) ∧
    (∀ a b,Live v a b ↔ ∃ x y,Live q x y ∧ trim h x=a ∧ trim h y=b) := by
  dsimp only
  exact ⟨cofinal_image (trim h) (orbit f T w nonempty),live_image (trim h) (orbit f T w nonempty)⟩

end Rule30Submission.StripRecurrent
