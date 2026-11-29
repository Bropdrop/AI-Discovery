import R029

namespace Rule30Submission.Capacity
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift
open Rule30Submission.SourceMemory Rule30Submission.Scale

def Allowed (b : Nat → Bool) := ∀ t, b t=true → b (t+1)=false

private def drive (b : Bool) (v : Row) := if v 1 then b else !(v 2)

private def right (b : Nat→Bool) (R : Row) : Nat→Row
  | 0 => R
  | t+1 => fun x => rule (if x=1 then drive (b t) (right b R t) else right b R t (x-1))
      (right b R t x) (right b R t (x+1))

private theorem first (b : Nat→Bool) (R : Row) (t : Nat) :
    right b R (t+1) 1= !(b t && right b R t 1) := by
  change rule (if (1:Int)=1 then _ else _) _ _=_
  simp only [ite_true,drive,show (1:Int)+1=2 by decide]
  cases b t <;> cases right b R t 1 <;> cases right b R t 2 <;> rfl

private theorem enabled (b : Nat→Bool) (R : Row) (one : R 1=true) (h : Allowed b) (t : Nat) :
    (b t && right b R t 1)=b t := by
  induction t with
  | zero => simp [right,one]
  | succ t ih =>
    rw [first,ih]
    cases v : b t
    · simp
    · simp [h t v]

private theorem driven (b : Nat→Bool) (R : Row) (t : Nat) (x : Int) :
    rh R (fun s=>drive (b s) (right b R s)) t x=right b R t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [rh,right,ih]

/-- The trace of genuine nonlinear bonds at one fixed site has exactly the
    binary language forbidding consecutive ones (unrestricted initial rows). -/
theorem bond_language (b : Nat→Bool) :
    (∃ v : Row, ∀ t,bond v t 0=b t) ↔ Allowed b := by
  constructor
  · rintro ⟨v,h⟩ t fired
    rw [←h t] at fired
    have ⟨l,r⟩:=Bool.and_eq_true_iff.mp fired
    rw [←h (t+1)]
    change (_ && rule (evol v t (0+1-1)) (evol v t (0+1)) (evol v t (0+1+1)))=false
    simp only [show (0:Int)+1-1=0 by decide,l,r,rule,Bool.true_or,Bool.xor_self,Bool.and_false]
  · intro h
    let R : Row:=fun x=>decide (x=1)
    let c (t : Nat):=drive (b t) (right b R t)
    refine ⟨conf R c,?_⟩
    intro t
    unfold bond
    rw [(realize R c).2,evol_conf]
    change (drive (b t) (right b R t) && rh R c t 1)=b t
    rw [driven]
    have e:=enabled b R (by rfl) h t
    cases v : right b R t 1 <;> simp [drive,v] at e ⊢
    exact e

/-- The same finite source language is available while holding every input
    coordinate outside its precise finite dependence interval fixed. -/
theorem finite_language (b : Nat→Bool) (h : Allowed b) (N : Nat) (outside : Row) :
    ∃ v : Row, (∀ x : Int, x< -(N:Int) ∨ (N:Int)+1<x → v x=outside x) ∧
    ∀ t≤N,bond v t 0=b t := by
  obtain ⟨u,hu⟩:=(bond_language b).2 h
  let v : Row:=fun x=> if -(N:Int)≤x ∧ x≤(N:Int)+1 then u x else outside x
  refine ⟨v,fun x hx=>ite_eq_right (by omega),?_⟩
  intro t ht
  rw [←hu t]
  unfold bond
  rw [light v u t 0 (fun y lo high=>ite_eq_left (by omega)),
      light v u t (0+1) (fun y lo high=>ite_eq_left (by omega))]

def centered (b : Nat→Bool) (t : Nat) (x : Int) := if x=0 then b t else false

private theorem symmetric (b : Nat→Bool) (t : Nat) (x : Int) :
    integrate (centered b) t (-x)=integrate (centered b) t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [integrate,add,L,three,show -x-1= -(x+1) by omega,
      show -x+1= -(x-1) by omega,ih,centered,neg_eq_zero]
    simp [Bool.xor_comm,Bool.xor_left_comm]

private theorem accumulated (b : Nat→Bool) (t : Nat) :
    integrate (centered b) t 0=parity b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [integrate,add,L,three,show (0:Int)-1= -(0+1) by decide,symmetric,ih,parity,
      centered,ite_true]
    simp [Bool.xor_comm]

/-- A single fixed mask keeps only the stationary central bond. At every
    dyadic width its Green readout is the cumulative parity of those bonds. -/
theorem dyadic_readout (b : Nat→Bool) (k : Nat) :
    response (centered b) (2^k) 0 0 = parity b (2^k) := by
  have h:=green (centered b) (2^k) 0 0
  simpa only [power_echo,Nat.zero_add,accumulated,parity,boundary,integrate,Bool.false_xor,
    Bool.xor_false] using h.symm

private def phase (w : Nat→Bool) (t : Nat) : Bool :=
  if t/2=0 then false else w (t/2).log2

private def events (w : Nat→Bool) (t : Nat) := xor (phase w t) (phase w (t+1))

private theorem permitted (w : Nat→Bool) : Allowed (events w) := by
  have even (k : Nat) : events w (2*k)=false := by
    simp only [events,phase,show (2*k+1)/2=(2*k)/2 by omega,Bool.xor_self]
  intro t ht
  by_cases e : t%2=0
  · rw [show t=2*(t/2) by omega,even] at ht
    contradiction
  · rw [show t+1=2*((t+1)/2) by omega,even]

private theorem event_parity (w : Nat→Bool) (t : Nat) : parity (events w) t=phase w t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [parity,events,ih]

private theorem parity_congr (b c : Nat→Bool) (n : Nat) (h : ∀ t<n,b t=c t) :
    parity b n=parity c n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity,parity,ih (fun t ht=>h t (by omega)),h n (by omega)]

def observe (v : Row) (k : Nat) := response (centered (fun t=>bond v t 0)) (2^(k+1)) 0 0

/-- All n dyadic readouts of one fixed central-bond mask may be prescribed
    independently, with the same exterior and the same spatial observation axis. -/
theorem prescribe (n : Nat) (outside : Row) (w : Nat→Bool) :
    ∃ v : Row, (∀ x : Int, x< -((2^n:Nat):Int) ∨ ((2^n:Nat):Int)+1<x → v x=outside x) ∧
      ∀ k<n,observe v k=w k := by
  obtain ⟨v,fixed,bits⟩:=finite_language (events w) (permitted w) (2^n) outside
  refine ⟨v,fixed,?_⟩
  intro k hk
  have lim : 2^(k+1)≤2^n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [observe,dyadic_readout,parity_congr _ (events w) _ (fun t ht=>bits t (by omega)),event_parity]
  simp only [phase,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),
    Nat.two_pow_pos k |>.ne',ite_false,Nat.log2_two_pow]

/-- Marked finite rows have identical entire exteriors, including two black
    bounding sites at a freely chosen separation from the variable interior. -/
def Marked (n margin : Nat) (v : Row) := ∀ x : Int,
  x< -(n:Int) ∨ (n:Int)+1<x →
    v x=decide (x= -(n:Int)-margin-2 ∨ x=(n:Int)+margin+3)

theorem marked_bounds (n margin : Nat) (v : Row) (h : Marked n margin v) :
    Bounded v ∧ v (-(n:Int)-margin-2)=true ∧
    v ((n:Int)+margin+3)=true := by
  refine ⟨⟨n+margin+3,?_⟩,?_,?_⟩
  · intro x hx; rw [h x (by omega),decide_eq_false (by omega)]
  · rw [h _ (by omega),decide_eq_true (by exact Or.inl rfl)]
  · rw [h _ (by omega),decide_eq_true (by exact Or.inr rfl)]

/-- A lossless row summary supporting even this one mask at the first n
    nontrivial dyadic widths has at least 2^n states on marked finite rows. -/
theorem state_bound (n margin : Nat) {S : Type} [Fintype S] (encode : Row→S) (read : S→Nat→Bool)
    (correct : ∀ v, Marked (2^n) margin v → ∀ k<n,read (encode v) k=observe v k) :
    2^n ≤ Fintype.card S := by
  classical
  let outside : Row:=fun x=>decide (x= -((2^n:Nat):Int)-margin-2 ∨ x=((2^n:Nat):Int)+margin+3)
  have realize' (f : Fin n→Bool) : ∃ v : Row, Marked (2^n) margin v ∧
      ∀ k : Fin n, read (encode v) k=f k := by
    obtain ⟨v,h,bits⟩:=prescribe n outside (fun k=>if h:k<n then f ⟨k,h⟩ else false)
    refine ⟨v,h,fun k=>?_⟩
    rw [correct v h k k.isLt,bits k k.isLt,dite_eq_left k.isLt]
  choose family _ values using realize'
  have injection : Function.Injective (fun f=>encode (family f)) := by
    intro f g eqn
    funext i
    exact (values f i).symm.trans ((congrArg (fun z=>read z i) eqn).trans (values g i))
  simpa using Fintype.card_le_of_injective _ injection

/-- The full restarted forward cone at width two reads only these two
    centered, genuinely nonlinear emissions. -/
theorem full_two (v : Row) (A : Nat) :
    response (CounterCone.cut v A) 2 A 0=xor (bond v (A+1) 0) (bond v A 0) := by
  simp [response,CounterCone.cut]

/-- On n successive disjoint two-tick blocks all words occur for the full
    restarted-cone rule, even with the extremal black sites and both edge
    strips fixed. This gives n independent choices in only 2n ticks. -/
theorem full_blocks (n margin : Nat) (f : Fin n→Bool) :
    ∃ v : Row, Marked (2*n) margin v ∧
      ∀ k : Fin n,response (CounterCone.cut v (2*k)) 2 (2*k) 0=f k := by
  let b (t : Nat) := if h:t%2=1 ∧ t/2<n then f ⟨t/2,h.2⟩ else false
  have h : Allowed b := by
    intro t ht
    by_cases e : t%2=1
    · exact dite_eq_right (by omega)
    · simp [b,e] at ht
  let outside : Row:=fun x=>decide (x= -((2*n:Nat):Int)-margin-2 ∨ x=((2*n:Nat):Int)+margin+3)
  obtain ⟨v,fixed,bits⟩:=finite_language b h (2*n) outside
  refine ⟨v,fixed,?_⟩
  intro k
  have low:=k.isLt
  rw [full_two,bits _ (by omega),bits _ (by omega)]
  simp [b,Nat.mul_add_div (by decide : 0<2),low]

end Rule30Submission.Capacity
