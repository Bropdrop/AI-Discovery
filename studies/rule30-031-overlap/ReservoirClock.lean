import R031
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.ReservoirClock
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen

/-- The three observable phase states are 00, 01 and 1*. -/
private def code (a b : Bool) : Fin 3 := if a then 2 else if b then 1 else 0
private def symb (v : Int→Bool) (t : Nat) (x : Int) :=
  code (evol v t x) (orCol v x t)
private def west (now next : Fin 3) :=
  code (xor (decide (next=2)) (decide (now≠0))) (decide (now=2) ||
    xor (decide (next=2)) (decide (now≠0)))

private theorem step (v : Int→Bool) (t : Nat) (x : Int) :
    symb v t (x-1)=west (symb v t x) (symb v (t+1) x) := by
  simp only [symb,orCol,show x-1+1=x by omega,Rule30FiniteConfigs.evol_left v t x]
  exact (by decide : ∀ a b c e : Bool,
    code (xor c (a || b)) (xor c (a || b) || a) =
      west (code a (a || b)) (code c (c || e))) _ _ _ _

private theorem phase_mod {α : Type} (f : Nat→α) (P : Nat) (pos : 0<P)
    (law : ∀ n,f (n+P)=f n) (s : Nat) : f s=f (s%P) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s<P
    · rw [Nat.mod_eq_of_lt h]
    · have eq:=law (s-P)
      rw [show s-P+P=s by omega] at eq
      exact eq.trans ((ih _ (by omega)).trans (congrArg f (Nat.mod_eq_sub_mod (by omega : P≤s)).symm))

private def walk {α : Type} (F : α→α) (start : α) : Nat→α
  | 0 => start
  | n+1 => F (walk F start n)

/-- A common temporal clock of the column and its white-phase right observations
    forces a common, ultimately periodic western spatial ray at every later age.
    Its spatial transient plus period is at most 3^P. -/
theorem masked_ray (v : Int→Bool) (T P : Nat) (i : Int) (positive : 0<P)
    (center : ∀ t≥T,evol v (t+P) i=evol v t i)
    (gate : ∀ t≥T,orCol v i (t+P)=orCol v i t) :
    ∃ a L : Nat, 0<L ∧ a+L≤3^P ∧ ∀ n s : Nat,
      evol v (T+s) (i-((a+n+L:Nat):Int))=evol v (T+s) (i-((a+n:Nat):Int)) := by
  let Word:=Fin P→Fin 3
  let F (w : Word) (r : Fin P) := west (w r) (w ⟨(r.val+1)%P,Nat.mod_lt _ positive⟩)
  let init (r : Fin P) := symb v (T+r.val) i
  let w:=walk F init
  have trace (d s : Nat) :
      symb v (T+s) (i-(d:Int))=w d ⟨s%P,Nat.mod_lt _ positive⟩ := by
    induction d generalizing s with
    | zero =>
      simp only [Nat.cast_zero,sub_zero]
      change symb v (T+s) i=symb v (T+s%P) i
      apply phase_mod (fun x=>symb v (T+x) i) _ positive _ s
      intro n
      simp only [symb,show T+(n+P)=T+n+P by omega,center (T+n) (by omega),gate (T+n) (by omega)]
    | succ d ih =>
      rw [show i-((d+1:Nat):Int)=i-(d:Int)-1 by omega,step,show T+s+1=T+(s+1) by omega,ih,ih]
      change west _ (w d ⟨(s+1)%P,_⟩)=west _ (w d ⟨(s%P+1)%P,_⟩)
      apply congrArg (west _)
      apply congrArg (w d)
      apply Fin.ext; exact (Nat.mod_add_mod ..).symm
  have build (u b : Nat) (lt : u<b) (bound : b≤3^P) (eq : w u=w b) :
      ∃ a L : Nat, 0<L ∧ a+L≤3^P ∧ ∀ n s : Nat,
        evol v (T+s) (i-((a+n+L:Nat):Int))=evol v (T+s) (i-((a+n:Nat):Int)) := by
    have same (n : Nat) : w (u+n)=w (b+n) := by
      induction n with
      | zero => exact eq
      | succ n ih => exact congrArg F ih
    refine ⟨u,b-u,by omega,by omega,?_⟩
    intro n s
    have h : symb v (T+s) (i-((u+n+(b-u):Nat):Int))=symb v (T+s) (i-((u+n:Nat):Int)) := by
      rw [trace,trace,show u+n+(b-u)=b+n by omega,same n]
    have decode (x : Int) : decide (symb v (T+s) x=2)=evol v (T+s) x := by
      unfold symb orCol code
      cases evol v (T+s) x <;> cases evol v (T+s) (x+1) <;> rfl
    exact (decode _).symm.trans ((congrArg (fun e : Fin 3=>decide (e=2)) h).trans (decode _))
  obtain ⟨x,y,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt
    (fun d : Fin (3^P+1)=>w d.val) (by simp [Word] : Fintype.card Word < _)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact build x.val y.val lt (by omega) eq
  · exact build y.val x.val gt (by omega) eq.symm

/-- At any late phase at which the row is nonzero the western periodic ray
    cannot be white. A white western tail would give this restarted row a
    leftmost black site, contrary to the kit's masked form of Jen's theorem. -/
theorem black_unbounded (v : Int→Bool) (T P : Nat) (i : Int) (positive : 0<P)
    (center : ∀ t≥T,evol v (t+P) i=evol v t i)
    (gate : ∀ t≥T,orCol v i (t+P)=orCol v i t)
    (s : Nat) (nonempty : ∃ p,evol v (T+s) p=true) (B : Int) :
    ∃ p<B,evol v (T+s) p=true := by
  let w:=evol v (T+s)
  change ∃ p<B,w p=true
  by_contra! quiet
  obtain ⟨p,on⟩:=nonempty
  change w p=true at on
  have lp : B≤p := by
    by_contra! h
    have e:=quiet p h; simp [on] at e
  have hex : ∃ n : Nat,w (B+(n:Int))=true := by
    exact ⟨(p-B).toNat,by rwa [show B+((p-B).toNat:Int)=p by omega]⟩
  let k:=Nat.find hex
  have first : ∀ x<B+(k:Int),w x=false := by
    intro x small
    by_cases left : x<B
    · cases h : w x
      · rfl
      · exact False.elim (quiet x left h)
    · have bad:=Nat.find_min hex (m:=(x-B).toNat) (by dsimp [k] at small; omega)
      have e : B+((x-B).toNat:Int)=x := by omega
      rw [e] at bad
      cases h : w x <;> simp [h] at *
  have cp (t : Nat) (_ : 0≤t) : evol w (t+P) i=evol w t i := by
    dsimp [w]
    simp only [←Rule30Submission.CounterLift.shift,show T+s+(t+P)=T+s+t+P by omega]
    exact center _ (by omega)
  have gp (t : Nat) (_ : 0≤t) : orCol w i (t+P)=orCol w i t := by
    simp only [orCol,w,←Rule30Submission.CounterLift.shift,show T+s+(t+P)=T+s+t+P by omega]
    exact gate _ (by omega)
  exact orCol_not_eventuallyPeriodic (Nat.find_spec hex) first i
    ⟨0,P,positive,cp⟩ ⟨0,P,positive,gp⟩

end Rule30Submission.ReservoirClock
