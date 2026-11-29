import AncestralComb

namespace Rule30Submission.AncestralRays
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.AncestralComb

def rays (m t : Nat) (x : Int) :=
  xor (decide (x=(t:Int)-1) && (t%2==1))
      (decide (x=(t:Int)+m-1) && evenSite x)

/-- The genuine aggregate source difference is identically zero off these
    two moving bonds, at arbitrary positive separation m. -/
theorem source (m : Nat) (hm : 0<m) (t : Nat) (x : Int) :
    xor (Q t x) (film m t x && film m t (x+1))=rays m t x := by
  by_cases before : x<(t:Int)-1
  · simp [Q,film,rays,show x<t by omega,show x+1<t by omega,
      show x≠(t:Int)-1 by omega,show x≠(t:Int)+m-1 by omega]
  by_cases west : x=(t:Int)-1
  · subst x
    have r:=R_one_eq t
    change cell t ((t:Int)-1)=(t%2==1) at r
    have b:cell t (t:Int)=true:=R_zero t
    simp only [Q,sub_add_cancel,b,Bool.and_true,film,ite_eq_left (show (t:Int)-1<t by omega),
      ite_eq_right (by omega : ¬(t:Int)<t),ite_eq_left (show (t:Int)<t+m by omega),r,rays,
      decide_true,Bool.true_and,decide_eq_false (by omega : (t:Int)-1≠(t:Int)+m-1),
      Bool.false_and,Bool.xor_false]
    by_cases h : t%2=1 <;> simp [evenSite,h,show (t:Int)%2=0 ↔ ¬t%2=1 by omega]
  have zero : Q t x=false := by
    rw [Q,cell_eq_false_of_gt t (x+1) (by omega),Bool.and_false]
  rw [zero,Bool.false_xor]
  by_cases east : x=(t:Int)+m-1
  · have cap : x+1=(t:Int)+m := by omega
    simp only [film,rays,decide_eq_false west,decide_eq_true east,Bool.true_and,Bool.false_and,
      Bool.false_xor,ite_eq_right (show ¬x<t by omega),ite_eq_left (show x<t+m by omega),
      ite_eq_right (show ¬x+1<t by omega),ite_eq_right (show ¬x+1<t+m by omega),
      decide_eq_true cap,Bool.and_true]
  · simp only [rays,decide_eq_false west,decide_eq_false east,Bool.false_and,Bool.false_xor]
    by_cases young : x<(t:Int)+m
    · have next : x+1<(t:Int)+m := by omega
      simp only [film,ite_eq_right (show ¬x<t by omega),ite_eq_right (show ¬x+1<t by omega),
        ite_eq_left young,ite_eq_left next]
      by_cases e : x%2=0 <;> simp [evenSite,e,show (x+1)%2=0 ↔ ¬x%2=0 by omega]
    · have a : film m t (x+1)=false := by
        simp [film,show ¬x+1<t by omega,show ¬x+1<t+m by omega,show x+1≠t+m by omega]
      rw [a,Bool.and_false]

def delta (m t : Nat) (x : Int) := xor (cell t x) (film m t x)

private theorem driven (m : Nat) (pos : 0<m) (t : Nat) (x : Int) :
    delta m (t+1) x=xor (L (delta m t) x) (rays m t x) := by
  rw [←source m pos]
  simp only [delta,cell,AncestralComb.update m pos,rule,Q,L,three]
  exact (by decide : ∀ a b c d e f : Bool, xor (xor a (b || c)) (xor d (e || f))=
    xor (xor (xor a d) (xor (xor b e) (xor c f))) (xor (b && c) (e && f))) _ _ _ _ _ _

/-- Rule 150 started at white and driven by the genuine difference of the two
    nonlinear emission histories. -/
def aggregate (m : Nat) : Nat→Field
  | 0 => fun _=>false
  | t+1 => add (L (aggregate m t)) (rays m t)

theorem split (m : Nat) (pos : 0<m) (t : Nat) (x : Int) :
    delta m t x=xor (run (delta m 0) t x) (aggregate m t x) := by
  induction t generalizing x with
  | zero => simp [run,aggregate]
  | succ t ih =>
    rw [driven m pos]
    simp only [aggregate,run,add,L,three,ih]
    simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

/-- An entire nonperiodic free center signal is matched exactly, forever, by
    a pair of genuine dynamical emission rays attached to the singleton and
    one finite alternate seed. -/
theorem permanent (m : Nat) (pos : 0<m) :
    (∀ t, aggregate m t 0=run (delta m 0) t 0) ∧
    ¬ EventuallyPeriodic (fun t=>aggregate m t 0) := by
  have eqn (t : Nat) : aggregate m t 0=run (delta m 0) t 0 := by
    have silent : delta m t 0=false := by
      rw [delta,←AncestralComb.exact m pos,center m pos,Bool.xor_self]
    have s:=split m pos t 0
    rw [silent] at s
    exact (by decide : ∀ a b : Bool, false=xor a b → b=a) _ _ s
  refine ⟨eqn,?_⟩
  have outer : Outer (delta m 0) m := by
    obtain ⟨_,left,cap,right⟩:=leftmost m pos
    have origin (x : Int) : film m 0 x=AncestralComb.seed m x := (AncestralComb.exact m pos 0 x).symm
    constructor
    · simp only [shell,delta,origin,cell,decide_eq_false (by omega : -(m:Int)≠0),
        decide_eq_false (by omega : (m:Int)≠0),left (-(m:Int)) (by omega),cap,Bool.false_xor]
    · intro j hj
      simp only [shell,delta,origin,cell,decide_eq_false (by omega : -(j:Int)≠0),
        decide_eq_false (by omega : (j:Int)≠0),left (-(j:Int)) (by omega),right (j:Int) (by omega),Bool.false_xor]
  simpa only [eqn] using asymmetric_trace (delta m 0) m outer


/-- At separation one, these two genuine emission histories reproduce the
    archived signature g at every age, hence also its protected difference H. -/
theorem protected_signature :
    (fun t=>aggregate 1 t 0)=Filter.g ∧
    Blocks.lag 1 (fun t=>aggregate 1 t 0)=Blocks.lag 1 Filter.g := by
  have initial (x : Int) : delta 1 0 x=decide (x=1) := by
    by_cases neg : x<0
    · have n0 : x≠0 := by omega
      have n1 : x≠1 := by omega
      simp [delta,film,cell,neg,n0,n1]
    · by_cases small : x<1
      · have e : x=0 := by omega
        subst x; decide
      · have n0 : x≠0 := by omega
        simp [delta,film,cell,neg,small,n0]
  have edge : Outer (delta 1 0) 1 := by
    constructor
    · simp [shell,initial]
    · intro j hj
      simp only [shell,initial,decide_eq_false (show -(j:Int)≠1 by omega),
        decide_eq_false (show (j:Int)≠1 by omega),Bool.false_xor]
  have eqn : (fun t=>aggregate 1 t 0)=Filter.g := by
    funext t
    rw [(permanent 1 (by decide)).1]
    change Filter.readout (delta 1 0) t=Filter.g t
    rw [Filter.one_shell _ edge,initial,decide_eq_false (by decide : (0:Int)≠1),Bool.false_xor]
  exact ⟨eqn,congrArg (Blocks.lag 1) eqn⟩

end Rule30Submission.AncestralRays
