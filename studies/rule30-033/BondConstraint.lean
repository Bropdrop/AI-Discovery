import MultiReset

namespace Rule30Submission.BondConstraint
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission MultiReset ResetTail

/-- With all three input bits complemented, the disagreement of the two
outputs is the spatial XOR on the central and eastern bits of either input. -/
theorem complement_step (a b c : Bool) :
    xor (rule a b c) (rule (!a) (!b) (!c)) = xor b c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem next_checker (p x : Int) : checker p (x+1)= !(checker p x) := by
  by_cases even : (x+p)%2=0
  · simp [checker,even,show (x+1+p)%2≠0 by omega]
  · simp [checker,even,show (x+1+p)%2=0 by omega]

private theorem opp_checker (p x : Int) : checker (p+1) x= !(checker p x) := by
  rw [←next_checker]
  simp only [checker,show x+(p+1)=x+1+p by omega]

private theorem stationary (p x : Int) : checker p x=step (checker p) x := by
  have left_:=next_checker p (x-1)
  rw [show x-1+1=x by omega] at left_
  unfold step
  rw [next_checker]
  exact (by decide : ∀ l c : Bool,c= !l → c=rule l c (!c)) _ _ left_

private theorem segment (f : Int→Bool) (s b : Int)
    (flip : ∀ x,s≤x → x<b → f (x+1)= !(f x)) :
    ∃ p : Int,∀ x,s≤x → x≤b → f x=checker p x := by
  let p:=if f s then -s else 1-s
  have base : f s=checker p s := by
    cases v:f s <;> simp [p,v,checker]
  have at_ (j : Nat) (bound : s+j≤b) : f (s+j)=checker p (s+j) := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      rw [show s+((j+1:Nat):Int)=s+j+1 by omega,flip _ (by omega) (by omega),
        ih (by omega),next_checker]
  refine ⟨p,fun x low high=>?_⟩
  simpa only [show s+((x-s).toNat:Int)=x by omega] using at_ (x-s).toNat (by omega)

/-- A prior matching center forces at least one agreement on one of the two
later rows throughout this eastern shell. The second row is needed only on
h ≤ x < 4h; the first must cover h-1 ≤ x ≤ 4h for the contrary hypothesis. -/
theorem shell (u v : Nat→Int→Bool)
    (du : ∀ t x,u (t+1) x=step (u t) x) (dv : ∀ t x,v (t+1) x=step (v t) x)
    (h : Nat) (center : u 0 0=v 0 0) :
    (∃ x : Int,(h:Int)-1≤x ∧ x≤4*(h:Int) ∧ u h x=v h x) ∨
      (∃ x : Int,(h:Int)≤x ∧ x<4*(h:Int) ∧ u (h+1) x=v (h+1) x) := by
  by_contra! none
  obtain ⟨first,second⟩:=none
  have flip (x : Int) (l : (h:Int)≤x) (r : x<4*(h:Int)) : u h (x+1)= !(u h x) := by
    have anti (y : Int) (lo : (h:Int)-1≤y) (hi : y≤4*(h:Int)) : v h y= !(u h y) :=
      (by decide : ∀ a b : Bool,a≠b → b= !a) _ _ (first y lo hi)
    have different:=second x l r
    rw [du,dv] at different
    simp only [step,anti (x-1) (by omega) (by omega),anti x (by omega) (by omega),
      anti (x+1) (by omega) (by omega)] at different
    have val := (by decide : ∀ a b : Bool,a≠b → xor a b=true) _ _ different
    rw [complement_step] at val
    exact (by decide : ∀ b c : Bool,xor b c=true → c= !b) _ _ val
  obtain ⟨p,word⟩:=segment (u h) h (4*(h:Int)) flip
  have old (w : Nat→Int→Bool) (dw : ∀ t x,w (t+1) x=step (w t) x) (phase : Int)
      (tape : ∀ x,(h:Int)≤x → x≤4*(h:Int) → w h x=checker phase x) :
      w 0 0=checker phase 0 := by
    have bridge:=ancestors w (fun _=>checker phase) dw (fun _ x=>stationary phase x)
      h h h (4*(h:Int)) phase (by omega) tape tape h le_rfl 0 (by omega) (by omega)
    simpa using bridge
  have left_:=old u du p word
  have right_:=old v dv (p+1) (by
    intro x lo hi
    rw [opp_checker,←word x lo hi]
    exact (by decide : ∀ a b : Bool,a≠b → b= !a) _ _ (first x (by omega) hi))
  rw [left_,right_,opp_checker] at center
  exact (by decide : ∀ b : Bool,b≠ !b) _ center

/-- If a lag-P singleton center is equal at one specified tick T, this
agreement recurs somewhere on the spatial shell at ages T+h or T+h+1. -/
theorem singleton (T P h : Nat) (center : cell T 0=cell (T+P) 0) :
    (∃ x : Int,(h:Int)-1≤x ∧ x≤4*(h:Int) ∧ cell (T+h) x=cell (T+P+h) x) ∨
    (∃ x : Int,(h:Int)≤x ∧ x<4*(h:Int) ∧ cell (T+h+1) x=cell (T+P+h+1) x) :=
  shell (fun t=>cell (T+t)) (fun t=>cell (T+P+t)) (fun _ _=>rfl) (fun _ _=>rfl) h center

/-- At every integer time, two complete solutions agreeing at the stationary
center throughout the past must have an eastern agreement in each of the
specified shells, in one of two consecutive rows. -/
theorem complete (u v : Int→Int→Bool)
    (du : ∀ t x,u (t+1) x=step (u t) x) (dv : ∀ t x,v (t+1) x=step (v t) x)
    (t : Int) (past : ∀ s≤t,u s 0=v s 0) (h : Nat) :
    (∃ x : Int,(h:Int)-1≤x ∧ x≤4*(h:Int) ∧ u t x=v t x) ∨
      (∃ x : Int,(h:Int)≤x ∧ x<4*(h:Int) ∧ u (t+1) x=v (t+1) x) := by
  let trace (w : Int→Int→Bool) (k : Nat) := w (t-h+k)
  have update (w : Int→Int→Bool) (dw : ∀ s x,w (s+1) x=step (w s) x) (k : Nat) (x : Int) :
      trace w (k+1) x=step (trace w k) x := by
    simpa only [trace,show t-(h:Int)+((k+1:Nat):Int)=t-h+k+1 by omega] using dw (t-h+k) x
  have agree : trace u 0 0=trace v 0 0 := by
    simpa only [trace,Nat.cast_zero,Int.add_zero] using past (t-h) (by omega)
  simpa only [trace,show t-(h:Int)+h=t by omega,show t-(h:Int)+((h+1:Nat):Int)=t+1 by omega]
    using shell (trace u) (trace v) (update u du) (update v dv) h agree

end Rule30Submission.BondConstraint
