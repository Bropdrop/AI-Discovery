import West

set_option maxHeartbeats 300000

namespace Rule30Submission.WestControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private theorem mod_time (t : Nat) (j : Int) : RayEther.field t j=RayEther.field (t%36) j :=
  (Function.Periodic.map_mod_nat (f:=fun s=>RayEther.field s j) (fun s=>RayEther.temporal s j) t).symm

private theorem untouched (H : Nat) (t j : Nat) (cap : t+j≤H) :
    Preload.site (Lock.finiteSeed H) Lock.clock t j=RayEther.field t (j:Int) := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      change Lock.finiteSeed H _=_
      simp only [Lock.finiteSeed,ite_eq_left (show (1:Int)≤((j+1:Nat):Int) ∧ ((j+1:Nat):Int)≤(H:Int)+1 by omega),
        Incoming.flip,ite_eq_right (show ¬((j+1:Nat):Int)=(H:Int)+1 by omega)]
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Preload.tick,ih _ (by omega),ih _ (by omega),ih _ (by omega),RayEther.update,
        show ((j+1:Nat):Int)-1=(j:Int) by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

/-- The first western front of the flipped eastern bit follows the open
ether diagonal exactly. There are no assumptions about later arrivals. -/
private theorem tip_bit (H t j : Nat) (align : H%36=0) (pos : 0<j) (front : t+j=H+1) :
    Preload.site (Lock.finiteSeed H) Lock.clock t j≠RayEther.field t (j:Int) := by
  induction t generalizing j with
  | zero =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    change Lock.finiteSeed H _ ≠ _
    simp only [Lock.finiteSeed,ite_eq_left (show 1≤((k+1:Nat):Int) ∧ ((k+1:Nat):Int)≤(H:Int)+1 by omega),
      Incoming.flip,ite_eq_left (show ((k+1:Nat):Int)=(H:Int)+1 by omega)]
    exact Bool.not_ne_self _
  | succ t ih =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [Preload.tick,RayEther.update,show ((k+1:Nat):Int)-1=(k:Int) by omega,
      show ((k+1:Nat):Int)+1=((k+2:Nat):Int) by omega,
      untouched H t k (by omega),untouched H t (k+1) (by omega),RayEther.white t (k+1:Nat) (by omega)]
    exact fun eqn => ih (k+2) (by omega) (by omega) (Bool.xor_right_inj.mp eqn)

/-- Arbitrarily many exact nearest-distance returns can precede a sudden
change 2 to 3 under one fixed nonconstant 36-clock. All observations,
including the predecessor black-run change, are taken in a single genuine
finite seed. The finite seed depends on the requested number of cycles. -/
theorem delayed (B : Nat) (positive : 0<B) : let H:=36*(B+1)
    ∃ u : Int→Bool,(∀ x : Int,x< -(H:Int)-4 ∨ (H:Int)+4<x → u x=false) ∧
      (∀ t≤H+2,evol u t 0=Lock.clock t) ∧
      (∀ j,1≤j → j≤B → let a:=36*j-1
        evol u a 1=false ∧ evol u a 2=true ∧
        (∀ k : Nat,k≤2 → evol u (a-1) (-(k:Int))=true) ∧ evol u (a-1) (-3)=false) ∧
      (evol u (H-1) 1=false ∧ evol u (H-1) 2=false ∧ evol u (H-1) 3=true ∧
        ∀ k : Nat,k≤4 → evol u (H-2) (-(k:Int))=true) := by
  intro H
  have hid : H=36*(B+1) := rfl
  let v := conf (Lock.finiteSeed H) Lock.clock
  let u (x : Int):=if -(H:Int)-4≤x ∧ x≤(H:Int)+4 then v x else false
  have keep (t : Nat) (x : Int) (left : -(H:Int)-4≤x-t) (right : x+t≤(H:Int)+4) :
      evol u t x=evol v t x := by
    apply CounterLift.light
    exact fun _ l h=>ite_eq_left ⟨by omega,by omega⟩
  have drive (t : Nat) (small : t≤H+2) : evol u t 0=Lock.clock t :=
    (keep t 0 (by omega) (by omega)).trans ((realize _ _).2 t)
  have site (t j : Nat) (pos : 0<j) (small : t+j≤H+4) :
      evol u t (j:Int)=Preload.site (Lock.finiteSeed H) Lock.clock t j := by
    rw [keep _ _ (by omega) (by omega)]
    change evol (conf _ _) _ _=_
    rw [evol_conf,ite_eq_left (by omega)]
    cases j with
    | zero => omega
    | succ j => rfl
  have prior (t j : Nat) (pos : 0<j) (cap : t+j≤H) :
      evol u t (j:Int)=RayEther.field (t%36) j :=
    ((site t j pos (by omega)).trans (untouched H t j cap)).trans (mod_time ..)
  have read (t : Nat) (small : t≤H+2) : evol u t 0=RayEther.field (t%36) 0 :=
    (drive t small).trans (mod_time ..)
  have flash (j : Nat) (lo : 1≤j) (hi : j≤B+1) : evol u (36*j-2) 0=true ∧
      evol u (36*j-1) 0=false ∧ evol u (36*j) 0=false ∧ evol u (36*j+1) 0=false ∧ evol u (36*j+2) 0=true := by
    rw [read _ (by omega),read _ (by omega),read _ (by omega),read _ (by omega),read _ (by omega),
      show (36*j-2)%36=34 by omega,show (36*j-1)%36=35 by omega,show (36*j)%36=0 by omega,
      show (36*j+1)%36=1 by omega,show (36*j+2)%36=2 by omega]
    decide +kernel
  have atH := flash (B+1) (by omega) le_rfl
  rw [←hid] at atH
  have tip : evol u (H-1) 1=false ∧ evol u (H-1) 2=false := by
    constructor
    · apply (prior (H-1) 1 (by decide) (by omega)).trans
      rw [show (H-1)%36=35 by omega];decide +kernel
    · apply (site (H-1) 2 (by decide) (by omega)).trans
      have diff:=tip_bit H (H-1) 2 (by omega) (by decide) (by omega)
      change Preload.site _ _ (H-1) 2 ≠ RayEther.field (H-1) 2 at diff
      rw [mod_time (H-1) 2,show (H-1)%36=35 by omega] at diff
      have on : RayEther.field 35 2=true := by decide +kernel
      rw [on] at diff
      exact Bool.eq_false_iff.mpr diff
  have back : evol u (H-2) 1=true ∧ evol u (H-2) 2=false := by
    constructor
    · apply (prior (H-2) 1 (by decide) (by omega)).trans
      rw [show (H-2)%36=34 by omega];decide +kernel
    · apply (prior (H-2) 2 (by decide) (by omega)).trans
      rw [show (H-2)%36=34 by omega];decide +kernel
  have lit : evol u (H-1) 3=true := by
    have top:=tip.2
    rw [show H-1=H-2+1 by omega,evol] at top ⊢
    change rule (evol u (H-2) 1) (evol u (H-2) 2) (evol u (H-2) 3)=false at top
    change rule (evol u (H-2) 2) (evol u (H-2) 3) _=true
    rw [back.1,back.2] at top
    rw [back.2]; exact (by decide : ∀ a b : Bool,rule true false a=false → rule false a b=true) _ _ top
  refine ⟨u,fun x h=>ite_eq_right (by rcases h with l|r <;> omega),drive,?_,tip.1,tip.2,lit,?_⟩
  · intro j lo hi a
    have at_:=flash j lo (by omega)
    have e1 : evol u a 1=false := by
      apply (prior a 1 (by decide) (by dsimp [a];omega)).trans
      rw [show a%36=35 by dsimp [a];omega];decide +kernel
    have e2 : evol u a 2=true := by
      apply (prior a 2 (by decide) (by dsimp [a];omega)).trans
      rw [show a%36=35 by dsimp [a];omega];decide +kernel
    have b : a-1=36*j-2 := by dsimp [a];omega
    have now : a-1+1=a := by dsimp [a];omega
    have pair:=WestReturn.coupled_faces u (a-1) 0 2 (by decide) (b ▸ at_.1)
      (fun h lt=>by
        interval_cases h
        · rw [now]; exact at_.2.1
        · rw [now,show a+1=36*j by dsimp [a];omega]; exact at_.2.2.1)
      (fun i positive less=>by
        obtain rfl : i=1 :=by omega
        change evol u (a-1+1) 1=false
        simpa only [now] using e1)
    have read_ : evol u (a+2) 0=false := by rw [show a+2=36*j+1 by dsimp [a];omega];exact at_.2.2.2.1
    refine ⟨e1,e2,?_,?_⟩
    · simpa only [Int.zero_sub] using pair.1
    · have end_:=pair.2
      change evol u (a-1) (-3)= !(xor (evol u (a-1+1+2) 0) (evol u (a-1+1) 2)) at end_
      simpa only [now,read_,e2,Bool.false_xor,Bool.not_true] using end_
  · have now : H-2+1=H-1 := by omega
    have pair:=WestReturn.coupled_faces u (H-2) 0 3 (by decide) atH.1
      (fun h less=>by
        interval_cases h
        · rw [now];exact atH.2.1
        · rw [now,show H-1+1=H by omega];exact atH.2.2.1
        · rw [now,show H-1+2=H+1 by omega];exact atH.2.2.2.1)
      (fun i pos lt=>by
        interval_cases i
        · rw [now,Int.zero_add];exact tip.1
        · rw [now,Int.zero_add];exact tip.2)
    have result : evol u (H-2) (-4)=true := by
      have end_:=pair.2
      change evol u (H-2) (-4)= !(xor (evol u (H-2+1+3) 0) (evol u (H-2+1) 3)) at end_
      simpa only [now,show H-1+3=H+2 by omega,atH.2.2.2.2,lit,Bool.xor_self,Bool.not_false] using end_
    intro k bound
    by_cases small:k≤3
    · simpa only [Int.zero_sub] using pair.1 k small
    · obtain rfl : k=4 := by omega
      exact result

end Rule30Submission.WestControl
