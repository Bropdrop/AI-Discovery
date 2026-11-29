import Ruliology.CellularAutomata.Rule30Realization
import Mathlib.Tactic

namespace Rule30Submission.TripleEther
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- Six time phases, with bit x at spatial residue x modulo 84. -/
private def rows : List Nat :=
  [7900140149162605388657134,13133659216385760414112291,12419522974139593911757684,
   14413263882558030489659671,9852958144484105576116144,15090804282298352318292121]
private def bit (a x : Nat) := (rows.getD a 0).testBit x
def field (t : Nat) (x : Int) := bit (t%6) (x%84).toNat

set_option maxRecDepth 10000 in
private theorem tiles : ∀ t : Fin 6, ∀ x : Fin 84,
    bit ((t.val+1)%6) x.val =
    rule (bit t.val ((x.val+83)%84)) (bit t.val x.val) (bit t.val ((x.val+1)%84)) := by
  decide +kernel

theorem tick (t : Nat) (x : Int) : field (t+1) x=
    rule (field t (x-1)) (field t x) (field t (x+1)) := by
  have v:=tiles ⟨t%6,by omega⟩ ⟨(x%84).toNat,by omega⟩
  simpa only [field,show (t%6+1)%6=(t+1)%6 by omega,
    show ((x%84).toNat+83)%84=((x-1)%84).toNat by omega,
    show ((x%84).toNat+1)%84=((x+1)%84).toNat by omega] using v

theorem orbit (t : Nat) (x : Int) : evol (field 0) t x = field t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [evol,ih,ih,ih,tick]

theorem center (t : Nat) : field t 0=decide (t%2=1) := by
  have h : ∀a:Fin 6,field a.val 0=decide (a.val%2=1) := by decide +kernel
  simpa only [field,Nat.mod_mod,show t%6%2=t%2 by omega] using h ⟨t%6,by omega⟩

def first (f g : Nat→Bool) (k : Nat) : Prop :=
    (∀ i : Fin k, f i.val=g i.val) ∧ f k≠g k

def mask (t : Nat) := field t 0 || field t 1

/-- Exact first western depth, eastern depth, and masked arrival. -/
def measures (a b L R H : Nat) : Prop :=
    first (fun i=>field a (-(i:Int))) (fun i=>field b (-(i:Int))) L ∧
    first (fun i=>field a i) (fun i=>field b i) R ∧
    first (fun i=>mask (a+i)) (fun i=>mask (b+i)) H

private theorem reduce (a b L R H : Nat) :
    measures a b L R H ↔ measures (a%6) (b%6) L R H := by
  simp only [measures,mask,field,Nat.mod_mod,Nat.mod_add_mod]

/-- Consecutive same-phase comparisons have identical first eastern depths,
western depths, and mask-arrival times. Their double-lag comparison also has a
genuine compensated arrival, strictly later than either individual arrival. -/
theorem overlapping (a p : Nat) (period : p%6=2) :
    (∀t,field (a+t) 0=field (a+p+t) 0 ∧ field (a+t) 0=field (a+2*p+t) 0) ∧
    (a%6=3 → measures a (a+p) 2 1 1 ∧ measures (a+p) (a+2*p) 2 1 1 ∧
      measures a (a+2*p) 4 2 3) ∧
    (a%6=4 → measures a (a+p) 1 1 0 ∧ measures (a+p) (a+2*p) 1 1 0 ∧
      measures a (a+2*p) 3 2 2) := by
  refine ⟨fun t=>by simp only [center,show (a+p+t)%2=(a+t)%2 by omega,
      show (a+2*p+t)%2=(a+t)%2 by omega,and_self],?_,?_⟩
  · intro h
    rw [reduce a (a+p),reduce (a+p) (a+2*p),reduce a (a+2*p),h,
      show (a+p)%6=5 by omega,show (a+2*p)%6=1 by omega]
    unfold measures first
    decide +kernel
  · intro h
    rw [reduce a (a+p),reduce (a+p) (a+2*p),reduce a (a+2*p),h,
      show (a+p)%6=0 by omega,show (a+2*p)%6=2 by omega]
    unfold measures first
    decide +kernel


/-- At each base phase 3 the same physical orbit supplies nontrivial masked
arrivals at ALL successive doubled lags, while every center comparison agrees
forever. The arrivals alternate between 1 and 3 because doubling interchanges
2 and 4 modulo 6. -/
theorem dyadic (a p k : Nat) (base : a%6=3) (period : p%6=2) :
    let lag:=2^k*p
    (∀ t,field (a+t) 0=field (a+lag+t) 0) ∧
      ((lag%6=2 ∧ measures a (a+lag) 2 1 1) ∨
       (lag%6=4 ∧ measures a (a+lag) 4 2 3)) := by
  dsimp only
  have residue : (2^k*p)%6=2 ∨ (2^k*p)%6=4 := by
    induction k with
    | zero => simp [period]
    | succ k ih =>
      rw [show 2^(k+1)*p=2*(2^k*p) by rw [pow_succ]; ring]
      omega
  refine ⟨fun t => by rw [center,center,show (a+2^k*p+t)%2=(a+t)%2 by omega],?_⟩
  rcases residue with h|h
  · left; refine ⟨h,?_⟩
    rw [reduce,base,show (a+2^k*p)%6=5 by omega]
    unfold measures first
    decide +kernel
  · right; refine ⟨h,?_⟩
    rw [reduce,base,show (a+2^k*p)%6=1 by omega]
    unfold measures first
    decide +kernel

end Rule30Submission.TripleEther
