import Mathlib.Data.Nat.Init
import Ruliology.CellularAutomata.Rule30Realization

namespace Rule30Submission.FreeWest
open Ruliology.CellularAutomata Rule30Jen

/-- Western columns forced by two one-sided temporal histories at sites 0 and 1. -/
def back (c e : Nat→Bool) : Nat→Nat→Bool
  | 0,t => c t
  | 1,t => xor (c (t+1)) (c t || e t)
  | d+2,t => xor (back c e (d+1) (t+1)) (back c e (d+1) t || back c e d t)

abbrev Field := Nat→Int→Bool
def update (u : Field) (t : Nat) (j : Int) :=
  u (t+1) j = rule (u t (j-1)) (u t j) (u t (j+1))

def filled (u : Field) (t : Nat) (j : Int) :=
  if j≤0 then back (fun s=>u s 0) (fun s=>u s 1) (-j).toNat t else u t j

private theorem center (u : Field) (t : Nat) : filled u t 0=u t 0 := rfl

/-- The whole nonnegative field, including the freely chosen eastern input,
remains exactly the same. -/
theorem same (u : Field) (t : Nat) {j : Int} (hj : 0≤j) : filled u t j=u t j := by
  by_cases h : j=0
  · subst j; rfl
  · simp [filled,show ¬j≤0 by omega]

private theorem western (u : Field) (d t : Nat) :
    update (filled u) t (-(d:Int)) := by
  let c:=fun s=>u s 0
  let e:=fun s=>u s 1
  have coordinate (i s : Nat) : filled u s (-(i:Int))=back c e i s := by simp [filled,c,e]
  cases d with
  | zero =>
    change filled u (t+1) 0=rule (filled u t (-1)) (filled u t 0) (filled u t 1)
    rw [center,center,same _ _ (by decide : (0:Int)≤1)]
    change c (t+1)=rule (back c e 1 t) (c t) (e t)
    exact (Rule30Realization.xor_xor_cancel _ _).symm
  | succ k =>
    unfold update
    rw [show -((k+1:Nat):Int)-1=-((k+2:Nat):Int) by omega,
      show -((k+1:Nat):Int)+1=-(k:Int) by omega,coordinate,coordinate,coordinate,coordinate]
    exact (Rule30Realization.xor_xor_cancel _ _).symm

/-- A free eastern edge of a finite strip may supply arbitrary inputs forever.
Every such trace, even if temporally nonperiodic, lifts through *all* western
sites simultaneously whenever only the update laws are imposed there. -/
theorem lift (u : Field) (E : Nat)
    (valid : ∀ t j,1≤j → j≤(E:Int) → update u t j) :
    ∀ t j,j≤(E:Int) → update (filled u) t j := by
  intro t j hi
  by_cases side : j≤0
  · simpa only [show -(((-j).toNat:Nat):Int)=j by omega] using western u (-j).toNat t
  · unfold update
    rw [same _ _ (by omega),same _ _ (by omega),same _ _ (by omega),same _ _ (by omega)]
    exact valid _ _ (by omega) hi

private theorem recover {v : Field} (t : Nat) (j : Int) (law : update v t j) :
    v t (j-1)=xor (v (t+1) j) (v t j || v t (j+1)) := by
  unfold update at law
  rw [law]; exact (Rule30Realization.xor_xor_cancel _ _).symm

/-- Exact western compatibility at the absolute launch age. The proposed
western row can be fixed arbitrarily far toward minus infinity. -/
theorem ancestry (u : Field) (E : Nat) (w : Nat→Bool)
    (valid : ∀ t j,1≤j → j≤(E:Int) → update u t j) :
    (∃ v : Field,(∀ t j,0≤j → v t j=u t j) ∧
      (∀ t j,j≤(E:Int) → update v t j) ∧ (∀ d : Nat,v 0 (-(d:Int))=w d)) ↔
    ∀ d, back (fun s=>u s 0) (fun s=>u s 1) d 0=w d := by
  constructor
  · rintro ⟨v,agree,law,initial⟩
    let c:=fun t=>u t 0
    let e:=fun t=>u t 1
    have unique (d : Nat) : ∀ t,v t (-(d:Int))=back c e d t := by
      induction d using Nat.twoStepInduction with
      | zero => intro t; exact agree t 0 (by decide)
      | one =>
        intro t
        change v t (0-1)=xor (u (t+1) 0) (u t 0 || u t 1)
        rw [recover t 0 (law _ _ (by omega)),agree (t+1) 0 (by decide),agree t 0 (by decide),agree t (0+1) (by decide)]
        rfl
      | more d ih jh =>
        intro t
        rw [show -((d+2:Nat):Int)=-((d+1:Nat):Int)-1 by omega, recover t _ (law _ _ (by omega)),
          show -((d+1:Nat):Int)+1=-(d:Int) by omega,ih,jh,jh];rfl
    intro d; exact (unique d 0).symm.trans (initial d)
  · intro h
    exact ⟨filled u,fun t _ h=>same _ _ h,lift u E valid,fun d=>by simpa [filled] using h d⟩

end Rule30Submission.FreeWest
