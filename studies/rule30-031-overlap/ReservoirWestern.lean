import OverlapOrbit
import Ruliology.CellularAutomata.Rule30FiniteConfigs

namespace Rule30Submission.ReservoirWestern
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.OverlapOrbit

/-- Two adjacent histories crossed through time N determine the western
    triangle of depth N, even when the two rows begin at different ages. -/
private theorem triangle (v : Int→Bool) (T A N : Nat)
    (cols : ∀ s≤N, evol v (T+s) 0=evol seedRow (A+s) 0 ∧
      evol v (T+s) 1=evol seedRow (A+s) 1) (d s : Nat) (h : d+s≤N) :
    evol v (T+s) (-(d:Int))=evol seedRow (A+s) (-(d:Int)) ∧
    evol v (T+s) (-(d:Int)+1)=evol seedRow (A+s) (-(d:Int)+1) := by
  induction d generalizing s with
  | zero => simpa using cols s (by omega)
  | succ d ih =>
    have curr:=ih s (by omega)
    have later:=(ih (s+1) (by omega)).1
    rw [show T+(s+1)=T+s+1 by omega,show A+(s+1)=A+s+1 by omega] at later
    constructor
    · rw [show -((d+1:Nat):Int)= -(d:Int)-1 by omega,
        Rule30FiniteConfigs.evol_left,Rule30FiniteConfigs.evol_left,later,curr.1,curr.2]
    · simpa only [show -((d+1:Nat):Int)+1= -(d:Int) by omega] using curr.1

/-- Exact necessity for reproducing both reference columns at any reference
    phase and any age of an unrestricted Rule 30 configuration. -/
theorem west_at_age (v : Int→Bool) (T A : Nat)
    (cols : ∀ s, evol v (T+s) 0=field (A+s) 0 ∧ evol v (T+s) 1=field (A+s) 1)
    (d : Nat) : evol v T (-(d:Int))=field A (-(d:Int)) := by
  have q (s : Nat) (_ : s≤d) : evol v (T+s) 0=evol seedRow (A+s) 0 ∧
      evol v (T+s) 1=evol seedRow (A+s) 1 := by simpa only [history] using cols s
  simpa only [Nat.add_zero,history] using (triangle v T A d q d 0 (by omega)).1

private theorem anchor (A : Nat) : ∃ j : Fin 4,field A (-(j.val:Int))=true := by
  have e : ∀ a : Fin 12, ∃ j : Fin 4,field a.val (-(j.val:Int))=true := by decide +kernel
  obtain ⟨j,h⟩:=e ⟨A%12,by omega⟩
  exact ⟨j,by simpa only [field,Nat.mod_mod] using h⟩

private theorem spatial_back (A : Nat) (x : Int) (n : Nat) :
    field A (x-138*(n:Int))=field A x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r:=spatial A (x-138*((n+1:Nat):Int))
    rw [show x-138*((n+1:Nat):Int)+138=x-138*(n:Int) by omega] at r
    exact r.symm.trans ih

/-- Every consecutive 138 depths contain a black reference site, in every
    temporal phase. Agreement of the two complete chamber traces forces the
    same unbounded western black sites in the actual row at age T. -/
theorem western_black (v : Int→Bool) (T A : Nat)
    (cols : ∀ s, evol v (T+s) 0=field (A+s) 0 ∧ evol v (T+s) 1=field (A+s) 1)
    (B : Nat) : ∃ d : Nat, B<d ∧ d≤B+138 ∧ evol v T (-(d:Int))=true := by
  obtain ⟨j,black⟩:=anchor A
  let n:=(B+138-j.val)/138
  let d:=j.val+138*n
  refine ⟨d,by dsimp [d,n]; omega,by dsimp [d,n]; omega,?_⟩
  rw [west_at_age _ T A cols d,show -(d:Int)= -(j.val:Int)-138*(n:Int) by dsimp [d]; omega,
    spatial_back,black]

/-- Linear ancestral cost of a finite paired shadow. In K complete 138-site
    blocks there are K distinct black sites, all at the same residue. -/
theorem shadow_budget (v : Int→Bool) (T A K : Nat)
    (cols : ∀ s≤138*K, evol v (T+s) 0=field (A+s) 0 ∧ evol v (T+s) 1=field (A+s) 1) :
    ∃ f : Fin K ↪ Fin (138*K+1), ∀ b : Fin K,
      138*b.val≤(f b).val ∧ (f b).val≤138*b.val+3 ∧
      evol v T (-((f b).val:Int))=true := by
  obtain ⟨j,black⟩:=anchor A
  let f (b : Fin K) : Fin (138*K+1) := ⟨j.val+138*b.val,by omega⟩
  have inj : Function.Injective f := by
    intro b c eq
    have cast:=congrArg Fin.val eq
    apply Fin.ext
    dsimp [f] at cast; omega
  refine ⟨⟨f,inj⟩,fun b=>?_⟩
  change 138*b.val≤j.val+138*b.val ∧ j.val+138*b.val≤138*b.val+3 ∧
    evol v T (-(↑(j.val+138*b.val):Int))=true
  refine ⟨by omega,by omega,?_⟩
  have q (s : Nat) (h : s≤138*K) : evol v (T+s) 0=evol seedRow (A+s) 0 ∧
      evol v (T+s) 1=evol seedRow (A+s) 1 := by simpa only [history] using cols s h
  have h:=(triangle v T A (138*K) q (j.val+138*b.val) 0 (by omega)).1
  simp only [Nat.add_zero,history] at h
  rw [h,show -(↑(j.val+138*b.val):Int)= -(j.val:Int)-138*(b.val:Int) by omega,
    spatial_back,black]

/-- At every singleton age a finite observation already distinguishes the pair
    of actual chamber columns from any temporal phase of the periodic reference.
    The single center by itself is not constrained by this paired test. -/
theorem singleton_pair_excluded (T A : Nat) :
    ∃ s≤T+138,cell (T+s) 0≠field (A+s) 0 ∨ cell (T+s) 1≠field (A+s) 1 := by
  by_contra! none
  have q (s : Nat) (le : s≤T+138) :
      evol seed (T+s) 0=evol seedRow (A+s) 0 ∧ evol seed (T+s) 1=evol seedRow (A+s) 1 := by
    simpa only [evol_seed,history] using none s le
  obtain ⟨j,black⟩:=anchor A
  let n:=(T+138-j.val)/138
  let d:=j.val+138*n
  have gt : T<d := by dsimp [d,n]; omega
  have bound : d≤T+138 := by dsimp [d,n]; omega
  have tmp:=(triangle seed T A (T+138) q d 0 (by omega)).1
  simp only [Nat.add_zero,evol_seed,history,cell_eq_false_of_lt T (-(d:Int)) (by omega)] at tmp
  rw [show -(d:Int)= -(j.val:Int)-138*(n:Int) by dsimp [d]; omega,
    spatial_back,black] at tmp
  contradiction

end Rule30Submission.ReservoirWestern
