import R034
import Preload

namespace Rule30Submission.Lock
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Preload

/-- One fixed nonconstant boundary, of least period 36. -/
def clock (t : Nat) := RayEther.field t 0

theorem clock_period (t : Nat) : clock (t+36)=clock t := RayEther.temporal t 0
theorem least (p : Nat) (h : ∀t,clock (t+p)=clock t) : 36∣p := RayEther.exact_period p h

/-- Keep only an explicit finite prefix of the ether, with its last site
flipped. Both sides outside the chosen positive interval are initially white. -/
def finiteSeed (H : Nat) (x : Int) :=
  if 1≤x ∧ x≤(H:Int)+1 then Incoming.flip (RayEther.field 0) ((H:Int)+1) x else false

private def trial (H : Nat) := Incoming.flip (RayEther.field 0) ((H:Int)+1)

private theorem early (H t : Nat) (x : Int) (bound : x+t<(H:Int)+1) :
    evol (trial H) t x=RayEther.field t x := by
  rw [←RayEther.history]
  apply CounterLift.light
  exact fun z _ hi=>ite_eq_right (by omega)

private theorem true_cone (H t j : Nat) (ht : t≤H) (hj : t+j≤H+1) :
    site (finiteSeed H) clock t j=evol (trial H) t (j:Int) := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => exact (early H 0 0 (by omega)).symm
    | succ j =>
      change finiteSeed H _=trial H _
      exact ite_eq_left ⟨by omega,by omega⟩
  | succ t ih =>
    cases j with
    | zero => exact (early H (t+1) 0 (by omega)).symm
    | succ j =>
      rw [Preload.tick,ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),
        ih (j+2) (by omega) (by omega),evol,
        show ((j+1:Nat):Int)-1=(j:Int) by omega,
        show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

private def refMask (t : Nat) := clock t || RayEther.field t 1

private theorem follows (H t : Nat) (before : t<H) : Mask (finiteSeed H) clock t=refMask t := by
  rw [Mask,true_cone H t 1 (by omega) (by omega)]
  change (clock t || evol (trial H) t 1)=refMask t
  rw [early H t 1 (by omega)]
  rfl

private theorem split (n : Nat) : Mask (finiteSeed (36*n)) clock (36*n)≠refMask (36*n) := by
  let H:=36*n
  have ray:=Incoming.open_ray (RayEther.field 0) ((H:Int)+1) H (fun s _=>by
    rw [RayEther.history]
    apply RayEther.white
    dsimp [H]; omega)
  rw [show (H:Int)+1-H=1 by omega,RayEther.history] at ray
  have white : clock H=false := RayEther.white H 0 (by dsimp [H];omega)
  change Mask (finiteSeed H) clock H≠refMask H
  rw [Mask,refMask,white,Bool.false_or,Bool.false_or,true_cone H H 1 (by omega) (by omega)]
  exact ray

theorem finite (H : Nat) : FiniteRight (finiteSeed H) := by
  exact ⟨H+1,fun j hj=>ite_eq_right (by omega)⟩

/-- One finite east seed defeats all clock-multiple periods simultaneously
at a common terminal white phase. Both observations in every pair are at
white phases, with starts at or after the requested transient. -/
theorem common_white (T B : Nat) :
    let H:=36*(T+B+1)
    ∀ q : Nat,0<q → q≤B →
      T≤H-36*q ∧ clock (H-36*q)=false ∧ clock H=false ∧
      Mask (finiteSeed H) clock (H-36*q)≠Mask (finiteSeed H) clock H := by
  intro H q pos bound
  have period : Function.Periodic refMask 36:=fun t=>by simp only [refMask,clock_period,RayEther.temporal]
  have white (t : Nat) (mod : t%36=0) : clock t=false := RayEther.white t 0 (by omega)
  have ends : H%36=0 := by dsimp [H];omega
  have starts : (H-36*q)%36=0 := by dsimp [H];omega
  refine ⟨by dsimp [H];omega,white _ starts,white _ ends,?_⟩
  rw [follows H _ (by dsimp [H];omega)]
  have eq : refMask (H-36*q)=refMask H := by
    rw [←period.map_mod_nat (H-36*q),←period.map_mod_nat H,starts,ends]
  exact eq ▸ (split (T+B+1)).symm

/-- Against each q in the requested finite range there is an actual q-lag
discrepancy after T, all under the same boundary and from the same finite
eastern seed. The seed depends on T and B. -/
theorem all_periods (T B : Nat) :
    let H:=36*(T+B+1)
    ∀ q : Nat,0<q → q≤B → ∃ s : Nat,T≤s ∧ s+q≤H ∧
      Mask (finiteSeed H) clock (s+q)≠Mask (finiteSeed H) clock s := by
  intro H q pos cap
  obtain ⟨lower,_,_,neq⟩:=common_white T B q pos cap
  change Mask (finiteSeed H) clock (H-36*q)≠Mask (finiteSeed H) clock H at neq
  change T≤H-36*q at lower
  by_contra! quiet
  let m:=Mask (finiteSeed H) clock
  have along (k : Nat) (small : k≤36) : m (H-36*q+k*q)=m (H-36*q) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have bound : (k+1)*q≤36*q := Nat.mul_le_mul_right _ small
      have step : H-36*q+(k+1)*q=(H-36*q+k*q)+q := by rw [Nat.succ_mul k q];omega
      have last : (H-36*q+k*q)+q≤H := by rw [Nat.succ_mul k q] at bound;dsimp [H] at *;omega
      rw [step]
      exact (quiet _ (by omega) last).trans (ih (by omega))
  have same:=along 36 (by omega)
  rw [show H-36*q+36*q=H by dsimp [H];omega] at same
  exact neq same.symm

/-- The boundary and finite eastern seed can be glued to an exact
whole-line Rule 30 configuration. Its western tail is unrestricted. -/
theorem genuine (T B : Nat) : ∃ v : Int→Bool,FiniteRight v ∧ (∀ t,evol v t 0=clock t) ∧
    ∀ q : Nat,0<q → q≤B → ∃ s≥T,
      (evol v (s+q) 0 || evol v (s+q) 1)≠(evol v s 0 || evol v s 1) := by
  let H:=36*(T+B+1)
  let R:=finiteSeed H
  let v:=conf R clock
  have c:=realize R clock
  have read (t : Nat) : (evol v t 0 || evol v t 1)=Mask R clock t := by
    rw [show evol v t 0=clock t by exact c.2 t]
    change (clock t || evol (conf R clock) t 1)=(clock t || rh R clock t 1)
    rw [evol_conf,ite_eq_left (by decide)]
  refine ⟨v,?_,c.2,fun q pos cap=>?_⟩
  · obtain ⟨K,valid⟩:=finite H
    exact ⟨K+1,fun j high=>(c.1 _ (by omega)).trans (valid j (by omega))⟩
  · obtain ⟨s,late,_,ne⟩:=all_periods T B q pos cap
    refine ⟨s,late,?_⟩
    rw [read,read]
    exact ne

end Rule30Submission.Lock
