import CentralFork

namespace Rule30Submission.SixClock
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceDecoder Rule30Submission.CentralFork

structure Six where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  deriving DecidableEq

private def symbol (w : Six) (i : Nat) := match i with
  | 0=>w.a | 1=>w.b | 2=>w.c | 3=>w.d | 4=>w.e | _=>w.f

/-- All twelve-phase clocks constrained by the six-tick toggle. -/
def value (w : Six) (n : Nat) := xor (symbol w (n%6)) (decide (6≤n%12))

private theorem toggle_value (w : Six) (n : Nat) : value w (n+6)= !value w n := by
  simp only [value,show (n+6)%6=n%6 by omega]
  by_cases h:6≤n%12
  · simp only [decide_eq_true h,decide_eq_false (by omega : ¬6≤(n+6)%12)]
    cases symbol w (n%6) <;> rfl
  · simp only [decide_eq_false h,decide_eq_true (by omega : 6≤(n+6)%12)]
    cases symbol w (n%6) <;> rfl

private def init (f : Nat→Bool) : Six := ⟨f 0,f 1,f 2,f 3,f 4,f 5⟩

private theorem complete_ (f : Nat→Bool) (change_ : ∀ t,f (t+6)= !f t) (s : Nat) :
    f s=value (init f) s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases early:s<6
    · interval_cases s <;> simp [init,value,symbol]
    · obtain ⟨n,rfl⟩ : ∃ n,s=n+6 := ⟨s-6,by omega⟩
      rw [change_,toggle_value,ih n (by omega)]

private def threeCode (p q r : Bool) := p.toNat+2*q.toNat+4*r.toNat
private def edgeCode (x y z : Bool) := 4*x.toNat+2*y.toNat+z.toNat
private def center6 (t : Nat) := (13:Nat).testBit (t%6)

private theorem convert_ (s : Nat) : (845:Nat).testBit (s%12)=center6 s := by
  unfold center6
  rw [show s%6=(s%12)%6 by omega]
  have h:=Nat.mod_lt s (by decide : 0<12)
  generalize s%12=n at h ⊢
  interval_cases n <;> decide

/-- The truth-table rows are center phases; the three chronological block
    bits index their entries. Bit 4r+2s+t allows the neighbor triple rst. -/
private def table (p code : Nat) :=
  let vals := match p with
    | 0 => [16,16,32,10,0,24,0,8] | 1 => [0,0,2,0,1,68,66,64]
    | 2 => [0,4,33,20,0,0,32,32] | 3 => [32,26,0,0,16,24,0,8]
    | 4 => [136,0,128,128,1,0,2,128] | _ => [64,64,2,68,64,0,3,0]
  vals.getD code 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem local_sound (p : Fin 6) (a b c d : Bool) :
    let t:=p.val
    let r:=rule (center6 t) a b
    let s:=rule a b c
    let z:=rule b c d
    let n:=rule (center6 (t+1)) r s
    let e:=rule r s z
    let h:=threeCode (read a (center6 t) (center6 (t+1)) b)
      (read r (center6 (t+1)) (center6 (t+2)) s) (read n (center6 (t+2)) (center6 (t+3)) e)
    (table t h).testBit (edgeCode a r n)=true := by decide +revert

/-- The transition bound is sound for every genuine full-line history,
    no constraints on the initial configuration or distant east. -/
private theorem genuine_edge (u : History) (law : Genuine u) (T : Nat)
    (ctr : ∀s,u (T+s) 0=(845:Nat).testBit (s%12)) (s : Nat) :
    (table (s%6) (threeCode (block u 0 (T+s)) (block u 0 (T+s+1)) (block u 0 (T+s+2)))).testBit
      (edgeCode (u (T+s) 1) (u (T+s+1) 1) (u (T+s+2) 1))=true := by
  let p : Fin 6 := ⟨s%6,Nat.mod_lt _ (by decide)⟩
  let t:=T+s
  have cc (j : Nat) : u (t+j) 0=center6 (p.val+j) := by
    dsimp [t,p]
    rw [Nat.add_assoc,ctr,convert_]
    unfold center6
    rw [Nat.mod_add_mod]
  have a0 : u t 0=center6 p.val := by simpa only [Nat.add_zero] using cc 0
  have one (v : Nat) : u (v+1) 1=rule (u v 0) (u v 1) (u v 2) := law v 1
  have two (v : Nat) : u (v+1) 2=rule (u v 1) (u v 2) (u v 3) := law v 2
  have three_ (v : Nat) : u (v+1) 3=rule (u v 2) (u v 3) (u v 4) := law v 3
  change (table p.val (threeCode (block u 0 t) (block u 0 (t+1)) (block u 0 (t+2)))).testBit
    (edgeCode (u t 1) (u (t+1) 1) (u (t+2) 1))=true
  simp only [extraction u law,Int.reduceAdd,show t+1+1=t+2 by omega,show t+2+1=t+3 by omega]
  rw [show t+2=t+1+1 by omega,one (t+1),two (t+1),one t,two t,three_ t]
  simp only [a0,cc 1,cc 2,cc 3]
  exact local_sound p (u t 1) (u t 2) (u t 3) (u t 4)

private def live (w : Six) : Nat→Bool→Bool→Bool
  | 0,_,_ => true
  | n+1,y,z =>
    let graph:=table (n%6) (threeCode (value w n) (value w (n+1)) (value w (n+2)))
    (graph.testBit (edgeCode false y z) && live w n false y) ||
      (graph.testBit (edgeCode true y z) && live w n true y)

private theorem follows (u : History) (law : Genuine u) (T : Nat)
    (ctr : ∀s,u (T+s) 0=(845:Nat).testBit (s%12)) (w : Six)
    (src : ∀s,block u 0 (T+s)=value w s) (n : Nat) :
    live w n (u (T+n) 1) (u (T+n+1) 1)=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g:=genuine_edge u law T ctr n
    rw [src n,show T+n+1=T+(n+1) by omega,src (n+1),show T+n+2=T+(n+2) by omega,src (n+2)] at g
    rw [show T+n+1=T+(n+1) by omega] at ih
    change (_ && _) || (_ && _) = true
    change (table (n%6) (threeCode (value w n) (value w (n+1)) (value w (n+2)))).testBit
      (edgeCode (u (T+n) 1) (u (T+(n+1)) 1) (u (T+(n+1)+1) 1))=true at g
    cases h:u (T+n) 1 <;> simp only [h] at g ih <;> simp [g,ih]

private def mask0 : Six := ⟨false,true,false,true,true,true⟩
private def mask6 : Six := ⟨true,false,true,false,false,false⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem survivor (w : Six) (a b : Bool) :
    live w 12 a b=true → w=mask0 ∨ w=mask6 := by
  rcases w with ⟨u,v,w,x,y,z⟩
  decide +revert

private theorem codes (n : Nat) :
    value mask0 n=(378:Nat).testBit (n%12) ∧ value mask6 n=(378:Nat).testBit ((n+6)%12) := by
  unfold value
  rw [show n%6=(n%12)%6 by omega,show (n+6)%12=(n%12+6)%12 by omega]
  have h:=Nat.mod_lt n (by decide : 0<12)
  generalize n%12=p at h ⊢
  interval_cases p <;> decide

/-- For this center clock an always-toggling two-tick block has precisely
    two possible clocks, interchanged by translation through six ticks. -/
theorem word (u : History) (law : Genuine u) (T : Nat)
    (ctr : ∀s,u (T+s) 0=(845:Nat).testBit (s%12))
    (toggle : ∀s,block u 0 (T+s+6)= !block u 0 (T+s)) :
    (∀s,block u 0 (T+s)=(378:Nat).testBit (s%12)) ∨
    (∀s,block u 0 (T+s)=(378:Nat).testBit ((s+6)%12)) := by
  let f (s : Nat) := block u 0 (T+s)
  have change_ (s : Nat) : f (s+6)= !f s := by simpa only [f,Nat.add_assoc] using toggle s
  have src (s : Nat) : block u 0 (T+s)=value (init f) s := complete_ f change_ s
  obtain a|a:=survivor (init f) _ _ (follows u law T ctr (init f) src 12)
  · exact Or.inl (fun s=>(src s).trans (a ▸ (codes s).1))
  · exact Or.inr (fun s=>(src s).trans (a ▸ (codes s).2))

end Rule30Submission.SixClock
