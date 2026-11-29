import R034

namespace Rule30Submission.CoupledLoss
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private structure State where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

private theorem state_ext {q r : State} (a : q.a=r.a) (b : q.b=r.b) (c : q.c=r.c) (d : q.d=r.d) : q=r := by
  cases q; cases r; simp_all

private def zero : State := ⟨false,false,false,false⟩

-- The four eastern boundary bits determine the next bit when scanning an
-- output row of the two-tick nonlinear map from east to west.
private def back (y : Bool) (s : State) : State :=
  ⟨xor (xor y (s.a||s.b)) (rule s.a s.b s.c || rule s.b s.c s.d),s.a,s.b,s.c⟩

private def walk (w : Nat→Bool) (s : State) : Nat→State
  | 0 => s
  | n+1 => back (w n) (walk w s n)

private def code (s : Fin 16) : State :=
  ⟨s.val.testBit 0,s.val.testBit 1,s.val.testBit 2,s.val.testBit 3⟩

private def uniform (w : Nat→Bool) (n : Nat) :=
  (List.finRange 16).all (fun i=>decide (walk w (code i) n=walk w zero n))

private def clip (w : Nat→Bool) (n : Nat) : BitVec n :=
  (BitVec.ofBoolListLE ((List.range n).map w)).cast (by simp)

private theorem reads (w : Nat→Bool) {n j : Nat} (small : j<n) :
    (clip w n).getLsbD j=w j := by
  simp [clip,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_range small]

private theorem finiteWalk (w : Nat→Bool) (n : Nat) (s : State) (k : Nat) (small : k≤n) :
    walk (clip w n).getLsbD s k=walk w s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk,walk,reads w (by omega),ih (by omega)]

-- Fixed tests of all possible local output suffixes. They are exhaustive
-- because any choice of the four input boundary bits extends indefinitely.
private theorem test8 : ∀ w : BitVec 8, uniform w.getLsbD 8=false := by decide +kernel
private theorem test9 : ∀ w : BitVec 9, uniform w.getLsbD 9=true →
    w.getLsbD 0=false ∧ (walk w.getLsbD zero 9).d=true := by decide +kernel
private theorem test10 : ∀ w : BitVec 10, uniform w.getLsbD 10=true →
    w.getLsbD 0=false ∨ (walk w.getLsbD zero 10).d=true := by decide +kernel

-- A prescribed entire output ray can be completed for every starting
-- four-bit inverse state. Bits farther east can be filled arbitrarily.
private def fill (b : Int) (w : Nat→Bool) (s : State) (x : Int) :=
  (walk w s (b+2-x).toNat).d

private theorem field (b : Int) (w : Nat→Bool) (s : State) (n : Nat) :
    let x:=b-(n:Int)
    let f:=fill b w s
    let q:=walk w s n
    f (x+2)=q.d ∧ f (x+1)=q.c ∧ f x=q.b ∧ f (x-1)=q.a ∧
      f (x-2)=(back (w n) q).a := by
  dsimp only
  simp only [fill,show (b+2-(b-(n:Int)+2)).toNat=n by omega,
    show (b+2-(b-(n:Int)+1)).toNat=n+1 by omega,
    show (b+2-(b-(n:Int))).toNat=n+2 by omega,
    show (b+2-(b-(n:Int)-1)).toNat=n+3 by omega,
    show (b+2-(b-(n:Int)-2)).toNat=n+4 by omega,walk,back,and_self]

private theorem realizes (b : Int) (w : Nat→Bool) (s : State) (n : Nat) :
    evol (fill b w s) 2 (b-n)=w n := by
  let x:=b-(n:Int)
  let f:=fill b w s
  obtain ⟨d,c,bb,a,h⟩:=field b w s n
  change rule (rule (f (x-1-1)) (f (x-1)) (f (x-1+1)))
    (rule (f (x-1)) (f x) (f (x+1))) (rule (f (x+1-1)) (f (x+1)) (f (x+1+1)))=w n
  rw [show x-1-1=x-2 by omega,show x-1+1=x by omega,show x+1-1=x by omega,
    show x+1+1=x+2 by omega]
  dsimp only [x,f]
  rw [a,bb,c,d,h]
  cases v : walk w s n with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> cases w n <;> rfl

/-- A semantic endpoint guarantee for the complete two-tick map: even after
fixing its entire western output half-line, every possible predecessor has
the given western prefix. No form of reset word is postulated. -/
def Forced (f : Int→Bool) (b c : Int) :=
  ∀ g : Int→Bool,(∀ x,x≤b → evol g 2 x=evol f 2 x) → ∀ x,x≤c → g x=f x

private theorem fixed (f : Int→Bool) (b c : Int) (force : Forced f b c)
    (n : Nat) (enough : b-(n:Int)+2≤c) :
    let w (j : Nat):=evol f 2 (b-j)
    uniform (clip w n).getLsbD n=true ∧ (walk (clip w n).getLsbD zero n).d=f (b-n+2) := by
  let w (j : Nat):=evol f 2 (b-j)
  have same (s : State) (x : Int) (low : x≤c) : fill b w s x=f x := by
    apply force _ _ x low
    intro y hy
    have e:=realizes b w s (b-y).toNat
    simpa only [show b-((b-y).toNat:Int)=y by omega,w] using e
  have fs (s : State) := field b w s n
  have unique (s : State) : walk w s n=walk w zero n := by
    obtain ⟨d0,c0,b0,a0,_⟩:=fs zero
    obtain ⟨d1,c1,b1,a1,_⟩:=fs s
    apply state_ext
    · rw [←a1,←a0,same _ _ (by omega),same _ _ (by omega)]
    · rw [←b1,←b0,same _ _ (by omega),same _ _ (by omega)]
    · rw [←c1,←c0,same _ _ (by omega),same _ _ (by omega)]
    · rw [←d1,←d0,same _ _ (by omega),same _ _ (by omega)]
  constructor
  · apply List.all_eq_true.mpr
    intro s _
    apply decide_eq_true
    rw [finiteWalk _ _ _ _ le_rfl,finiteWalk _ _ _ _ le_rfl,unique]
  · rw [finiteWalk _ _ _ _ le_rfl,←(fs zero).1,same _ _ enough]

/-- The two-tick loss is at least eight, up to a telescoping endpoint bit.
An exceptional seven-site loss requires the upper bit to be white and the
lower bit black. Paying the same exceptional gain twice requires an
intervening loss of at least nine. -/
theorem potential (f : Int→Bool) (b c : Int) (force : Forced f b c) :
    c+8+((evol f 2 b).toNat:Int)≤b+((f c).toNat:Int) := by
  let w (j : Nat):=evol f 2 (b-j)
  by_cases shallow : b-6≤c
  · have h:=(fixed f b c force 8 (by omega)).1
    have bad:=test8 (clip w 8)
    exact False.elim (Bool.noConfusion (h.symm.trans bad))
  by_cases seven : c=b-7
  · obtain ⟨h,d⟩:=fixed f b c force 9 (by omega)
    obtain ⟨light,dark⟩:=test9 (clip w 9) h
    rw [reads w (by decide : 0<9)] at light
    have wc : w 0=evol f 2 b := by simp [w]
    rw [wc] at light
    have eq : f c=true := by simpa only [show b-(9:Nat)+2=c by omega] using d.symm.trans dark
    rw [eq,light]; simp; omega
  by_cases eight : c=b-8
  · obtain ⟨h,d⟩:=fixed f b c force 10 (by omega)
    rcases test10 (clip w 10) h with light|dark
    · rw [reads w (by decide : 0<10)] at light
      have wc : w 0=evol f 2 b := by simp [w]
      rw [wc] at light
      rw [light]; simp; omega
    · have eq : f c=true := by simpa only [show b-(10:Nat)+2=c by omega] using d.symm.trans dark
      rw [eq]; cases evol f 2 b <;> simp <;> omega
  · cases evol f 2 b <;> cases f c <;> simp <;> omega

/-- Two verifiable staggered 010 markers in the western output and the
intermediate row force every completion to agree with f on a far-west
tail. In this case even restricting all trial inputs to finite support
does not improve the two-tick bound. -/
theorem finite_potential (f : Int→Bool) (bounded : CounterLift.Bounded f)
    (b c p q : Int) (upper : p+2≤b) (lower : q+2<p)
    (first_ : ResetTail.Reset (ResetTail.step (ResetTail.step f)) p 1)
    (second_ : ResetTail.Reset (ResetTail.step f) q 1)
    (test : ∀ g : Int→Bool,CounterLift.Bounded g →
      (∀ x,x≤b → evol g 2 x=evol f 2 x) → ∀ x,x≤c → g x=f x) :
    c+8+((evol f 2 b).toNat:Int)≤b+((f c).toNat:Int) := by
  apply potential
  intro g agree
  have mid (x : Int) (west : x<p) : ResetTail.step f x=ResetTail.step g x :=
    MultiReset.pinned (ResetTail.step f) (ResetTail.step g) x p west
      (fun y _ hi=>(agree y (by omega)).symm) first_
  have tail_ (x : Int) (west : x<q) : f x=g x :=
    MultiReset.pinned f g x q west (fun y _ hi=>mid y (by omega)) second_
  let e:=max (b+2) c
  let z (x : Int):=if x≤e then g x else false
  obtain ⟨R,out⟩:=bounded
  have fin : CounterLift.Bounded z := by
    let S:=R+(-q).toNat+e.toNat+1
    refine ⟨S,fun x hx=>?_⟩
    by_cases cap : x≤e
    · rw [show z x=g x from ite_eq_left cap,←tail_ x (by dsimp [S] at hx; omega)]
      exact out x (by dsimp [S] at hx; omega)
    · exact ite_eq_right cap
  have top (x : Int) (small : x≤b) : evol z 2 x=evol f 2 x :=
    (CounterLift.light z g 2 x (fun y _ hi=>ite_eq_left
      (show y≤e from (show y≤b+2 by omega).trans (le_max_left ..)))).trans (agree x small)
  intro x le
  have eq:=test z fin top x le
  exact (show z x=g x from ite_eq_left (le.trans (le_max_right ..))).symm.trans eq

/-- Successive two-tick cuts share the intermediate endpoint bit, so the
potential cancels even when every output bit arbitrarily far west is used. -/
theorem block_cost (u : Nat→Int→Bool) (r : Nat→Int) (k : Nat)
    (evolves : ∀ j<k,evol (u (j+1)) 2=u j)
    (forced : ∀ j<k,Forced (u (j+1)) (r j) (r (j+1))) :
    r k+8*(k:Int)+((u 0 (r 0)).toNat:Int)≤r 0+((u k (r k)).toNat:Int) := by
  have each (n : Nat) (cap : n≤k) :
      r n+8*(n:Int)+((u 0 (r 0)).toNat:Int)≤r 0+((u n (r n)).toNat:Int) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have lt : n<k := by omega
      have h:=potential (u (n+1)) (r n) (r (n+1)) (forced n lt)
      rw [evolves n lt] at h
      have old:=ih (by omega)
      omega
  exact each k le_rfl

/-- Reaching the original singleton's western edge by this broader class
of two-tick certificates still requires 3b≤5h+2. -/
theorem necessary_depth (u : Nat→Int→Bool) (r : Nat→Int) (k b h : Nat)
    (start : r 0≤0) (evolves : ∀ j<k,evol (u (j+1)) 2=u j)
    (forced : ∀ j<k,Forced (u (j+1)) (r j) (r (j+1)))
    (left_reach : b≤h+4*k) (right_reach : (2*k:Int)-(b:Int)≤r k) : 3*b≤5*h+2 := by
  have bound:=block_cost u r k evolves forced
  have bit : (u k (r k)).toNat≤1 := by cases u k (r k) <;> decide
  omega

def stripe (x : Int) := decide (x%2=1)

private theorem stripe_step (x : Int) : ResetTail.step stripe x=stripe x := by
  by_cases even : x%2=0
  · simp [stripe,ResetTail.step,rule,even,show (x-1)%2=1 by omega,show (x+1)%2=1 by omega]
  · simp [stripe,ResetTail.step,rule,show x%2=1 by omega,
      show (x-1)%2=0 by omega,show (x+1)%2=0 by omega]

private theorem invertStripe (g : Int→Bool) (b : Int)
    (same : ∀ x,x≤b → ResetTail.step g x=stripe x) :
    ∀ x,x≤(if b%2=0 then b-3 else b-4) → g x=stripe x := by
  let p:=if b%2=0 then b-2 else b-3
  have phase : p%2=0 := by dsimp [p]; split <;> omega
  have right : p+2≤b := by dsimp [p]; split <;> omega
  have word : ResetTail.Reset (ResetTail.step stripe) p 1 := by
    refine ⟨?_,?_,?_⟩
    · simp [stripe_step,stripe,phase]
    · rw [stripe_step]
      change decide ((p+1+1)%2=1)=false
      rw [show (p+1+1)%2=0 by omega]; decide
    · intro j small
      simp [stripe_step,stripe,show (p+(j:Int)+1)%2=1 by omega]
  intro x left
  apply Eq.symm
  apply MultiReset.pinned stripe g x p (by dsimp [p]; split at * <;> omega) _ word
  intro y _ cap
  rw [stripe_step,same y (by omega)]

/-- The seven-site exception and the eight-site repeated loss both occur
on one genuine fixed background. -/
theorem sharp (b : Int) : Forced stripe b (if b%2=0 then b-7 else b-8) := by
  intro g out
  have first_ : ∀ x,x≤b → ResetTail.step (ResetTail.step g) x=stripe x := by
    intro x cap
    have eq:=out x cap
    change ResetTail.step (ResetTail.step g) x=ResetTail.step (ResetTail.step stripe) x at eq
    rwa [funext stripe_step,stripe_step] at eq
  have down:=invertStripe (ResetTail.step g) b first_
  by_cases even : b%2=0
  · simp only [ite_eq_left even] at down ⊢
    simpa only [ite_eq_right (show (b-3)%2≠0 by omega),show b-3-4=b-7 by omega] using
      invertStripe g (b-3) down
  · simp only [ite_eq_right even] at down ⊢
    simpa only [ite_eq_right (show (b-4)%2≠0 by omega),show b-4-4=b-8 by omega] using
      invertStripe g (b-4) down

end Rule30Submission.CoupledLoss
