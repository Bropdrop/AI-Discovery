import ReturnGap
import Mathlib.Data.List.PeriodicityLemma

namespace Rule30Submission.OrbitControl
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.PopulationFront

/-- A clock of period H and its q-shift either disagree before H-gcd(H,q)
    or agree at every observation. Fine–Wilf is applied to one finite word. -/
theorem clock (f : Nat→Bool) (H q : Nat) (hp : 0<H) (qp : 0<q)
    (per : ∀ t, f (t+H)=f t)
    (same : ∀ t, t<H-H.gcd q → f (t+q)=f t) : ∀ t, f (t+q)=f t := by
  let g:=H.gcd q
  have gH : g≤H := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
  have gq : g≤q := Nat.le_of_dvd qp (Nat.gcd_dvd_right ..)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hp
  let N:=H+q-g
  let w:=(List.range N).map f
  have length : w.length=N := by simp [w]
  have lookup (t : Nat) (lt : t<N) : w[t]?=some (f t) := by
    simp [w,List.getElem?_range lt]
  have natural_ : w.HasPeriod H := by
    rw [List.hasPeriod_iff_getElem?]
    intro t room
    rw [length] at room
    rw [lookup _ (by omega),lookup _ (by omega),per]
  have tested : w.HasPeriod q := by
    rw [List.hasPeriod_iff_getElem?]
    intro t room
    rw [length] at room
    rw [lookup _ (by omega),lookup _ (by omega),same _ (by dsimp [N,g] at *; omega)]
  have fine : w.HasPeriod g := natural_.gcd tested (by rw [length])
  have normal (t : Nat) : f t=f (t%g) := by
    have ltH : t%H<H := Nat.mod_lt _ hp
    have ltN : t%H<N := by dsimp [N]; omega
    have word:=List.hasPeriod_iff_forall_getElem?_mod.mp fine (t%H) (length ▸ ltN)
    rw [lookup _ ltN,lookup _ (by have := Nat.mod_lt (t%H) gp; omega)] at word
    have reduce := Function.Periodic.map_mod_nat (f:=f) per t
    rw [Nat.mod_mod_of_dvd t (Nat.gcd_dvd_left H q)] at word
    exact reduce.symm.trans (Option.some.inj word)
  intro t
  rw [normal (t+q),normal t, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right H q)]
  simp

/-- Once an aligned eastern prefix covers the missing gcd classes, global
    temporal periodicity of the driven half forces the two phases to agree
    at every site and all later ticks. -/
theorem collapse (u : Hist) (dyn : Driven u) (H q K : Nat) (hp : 0<H) (qp : 0<q)
    (period : ∀ t x,u (t+H) x=u t x) (center : ∀ t,u (t+q) 0=u t 0)
    (word : ∀ x,0<x → x≤K → u q x=u 0 x) (enough : H-H.gcd q≤K) :
    ∀ t x,u (t+q) x=u t x := by
  have triangle (t x : Nat) (room : t+x≤K) : u (t+q) x=u t x := by
    induction t generalizing x with
    | zero =>
      cases x with
      | zero => exact center 0
      | succ x => simpa only [Nat.zero_add] using word (x+1) (by omega) (by omega)
    | succ t ih =>
      cases x with
      | zero => exact center _
      | succ x =>
        rw [show t+1+q=t+q+1 by omega,dyn,dyn,ih x (by omega),ih (x+1) (by omega),
          ih (x+2) (by omega)]
  have eastern := clock (fun t=>u t 1) H q hp qp (fun t=>period t 1)
    (fun t small=>triangle t 1 (by omega))
  obtain ⟨S,sp,_,shift⟩:=ReturnGap.eastern_cycle u dyn H hp period
  let Match (x : Nat) := ∀ t,u (t+q) x=u t x
  have left (x : Nat) (a : Match (x+1)) (b : Match (x+2)) : Match x := by
    intro t
    have first:=dyn (t+q) x
    have second:=dyn t x
    have nxt:=a (t+1)
    rw [show t+1+q=t+q+1 by omega,first,second,a t,b t] at nxt
    cases h:u t (x+1) <;> cases j:u t (x+2) <;> simpa [rule,h,j] using nxt
  have sub (d : Nat) (small : d≤S) : Match (S-d) ∧ Match (S-d+1) := by
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      constructor
      · intro t; simpa only [Nat.zero_add] using
          (shift (t+q) 0).trans ((center t).trans (shift t 0).symm)
      · intro t; simpa only [Nat.add_comm 1 S] using
          (shift (t+q) 1).trans ((eastern t).trans (shift t 1).symm)
    | succ d ih =>
      obtain ⟨a,b⟩:=ih (by omega)
      have eq : S-(d+1)+1=S-d := by omega
      refine ⟨left _ (eq ▸ a) ?_,eq ▸ a⟩
      rwa [show S-(d+1)+2=S-d+1 by omega]
  intro t x
  have r:=sub (S-(x%S)) (by omega)
  have modlt:=Nat.mod_lt x sp
  rw [show S-(S-(x%S))=x%S by omega] at r
  have red (s : Nat) := Function.Periodic.map_mod_nat (f:=u s) (shift s) x
  exact (red (t+q)).symm.trans ((r.1 t).trans (red t))

end Rule30Submission.OrbitControl
