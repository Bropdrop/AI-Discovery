import Capacity

namespace Rule30Submission.CapacitySeed
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift Rule30Submission.Scale

/-- At a preparation tick the center input makes the next right neighbor black
    while the present central bond is white. The following center input is free. -/
private def policy (T : Nat) (word : Nat→Bool) (t : Nat) (v : Row) :=
  if t≤T then cell t 0 else if (t-(T+1))%2=0 then !(v 1 || v 2)
  else word ((t-(T+1))/2)

private def driven (T : Nat) (w : Nat→Bool) : Nat→Row
  | 0 => seed
  | t+1 => fun x=>rule (if x=1 then policy T w t (driven T w t) else driven T w t (x-1))
      (driven T w t x) (driven T w t (x+1))

private def center (T : Nat) (w : Nat→Bool) (t : Nat) := policy T w t (driven T w t)

private theorem driven_exact (T : Nat) (w : Nat→Bool) (t : Nat) (x : Int) :
    rh seed (center T w) t x=driven T w t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [rh,driven,ih,center]

private def programmed (T : Nat) (w : Nat→Bool) := conf seed (center T w)

private theorem output (T : Nat) (w : Nat→Bool) (t : Nat) :
    bond (programmed T w) t 0 = (center T w t && driven T w t 1) := by
  unfold bond programmed
  rw [(realize seed _).2,evol_conf]
  change (_ && rh seed (center T w) t 1)=_
  rw [driven_exact]

private theorem prep (T k : Nat) (w : Nat→Bool) :
    center T w (T+1+2*k)= !(driven T w (T+1+2*k) 1 || driven T w (T+1+2*k) 2) := by
  simp [center,policy,show ¬T+1+2*k≤T by omega]

private theorem fire (T k : Nat) (w : Nat→Bool) :
    center T w (T+1+2*k+1)=w k := by
  have eqn : T+1+2*k+1-(T+1)=2*k+1 := by omega
  simp [center,policy,show ¬T+1+2*k+1≤T by omega,eqn,show (2*k+1)/2=k by omega]

private theorem pair (T k : Nat) (w : Nat→Bool) :
    bond (programmed T w) (T+1+2*k) 0=false ∧ bond (programmed T w) (T+1+2*k+1) 0=w k := by
  let t:=T+1+2*k
  have on : driven T w (t+1) 1=true := by
    change rule (if (1:Int)=1 then center T w t else _) (driven T w t 1) (driven T w t 2)=true
    rw [ite_eq_left rfl,show center T w t=_ from prep T k w]
    cases driven T w t 1 <;> cases driven T w t 2 <;> rfl
  constructor
  · rw [output,prep]
    change (_ && driven T w t 1)=false
    cases driven T w t 1 <;> cases driven T w t 2 <;> rfl
  · rw [output,fire,on,Bool.and_true]

private theorem agree (T : Nat) (w : Nat→Bool) (x : Int) (h : -(T:Int)≤x) :
    programmed T w x=seed x := by
  have base : conf seed (fun t=>cell t 0)=seed := by
    apply unique
    · exact (realize seed _).1
    · intro t; rw [(realize seed _).2,evol_seed]
  by_cases east : 1≤x
  · exact (realize seed _).1 x east
  · rw [←congrFun base x]
    simp only [programmed,conf,ite_eq_right east]
    apply lc_congr
    intro t ht
    exact ite_eq_left (by omega)

/-- Finite alternatives can share the entire singleton seed from -T eastward
    and both extreme black sites with each other. On n consecutive, genuine,
    full width-two cones after T their readouts can be prescribed arbitrarily.
    All variable initial bits lie in an interval of only 2n western sites. -/
theorem prescribed_after_singleton (T n margin : Nat) (w : Nat→Bool) :
    let K:=T+2*n
    ∃ v : Row, Bounded v ∧
      (∀ x : Int, -(T:Int)≤x → v x=seed x) ∧
      (∀ x : Int, x< -(K:Int) → v x=decide (x= -(K:Int)-margin-2)) ∧
      ∀ k<n,response (CounterCone.cut v (T+1+2*k)) 2 (T+1+2*k) 0=w k := by
  let K:=T+2*n
  let v : Row:=fun x=>if x< -(K:Int) then decide (x= -(K:Int)-margin-2) else programmed T w x
  refine ⟨v,⟨K+margin+2,?_⟩,?_,fun x h=>ite_eq_left h,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · rw [show v x=_ from ite_eq_left (by omega : x< -(K:Int)),decide_eq_false (by omega)]
    · rw [show v x=_ from ite_eq_right (by omega : ¬x< -(K:Int)),agree _ _ x (by omega)]
      exact decide_eq_false (by omega)
  · intro x hx
    dsimp only [v]
    rw [ite_eq_right (by dsimp [K]; omega),agree _ _ _ hx]
  · intro k hk
    have copy (t : Nat) (ht : t≤K) : bond v t 0=bond (programmed T w) t 0 := by
      unfold bond
      rw [light v _ t 0 (fun y l r=>ite_eq_right (by omega)),
          light v _ t (0+1) (fun y l r=>ite_eq_right (by omega))]
    rw [Capacity.full_two,copy _ (by dsimp [K]; omega),copy _ (by dsimp [K]; omega),
      (pair T k w).1,(pair T k w).2,Bool.xor_false]

/-- The shared seed half-line fixes an entire spacetime half-plane, including
    every stationary central observation through T. -/
theorem shared_history (T : Nat) (v : Row) (agree_seed : ∀ x : Int,-(T:Int)≤x → v x=seed x)
    (t : Nat) (x : Int) (h : (t:Int)-T≤x) : evol v t x=cell t x := by
  rw [←evol_seed]
  exact light v seed t x (fun y l r=>agree_seed y (by omega))

end Rule30Submission.CapacitySeed
