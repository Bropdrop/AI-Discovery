import PopulationFront
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.ReturnGap
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.PopulationFront

-- Every repeated pair in a backward orbit propagates to its left.
private theorem propagate {α : Type} (F : α→α) (s : Nat→α) (step : ∀ n,F (s (n+1))=s n)
    (a b k : Nat) (eq : s (a+k)=s (b+k)) : s a=s b := by
  induction k with
  | zero => exact eq
  | succ k ih =>
    apply ih
    simpa only [Nat.add_succ,step] using congrArg F eq

/-- A right-infinite chain under a deterministic westward update is on one
    spatial cycle from its first site. No injectivity of the update is needed. -/
private theorem reverse_cycle {α : Type} [Fintype α]
    (F : α→α) (s : Nat→α) (step : ∀ n,F (s (n+1))=s n) :
    ∃ q : Nat, 0<q ∧ q≤Fintype.card α ∧ ∀ n,s (n+q)=s n := by
  classical
  let C:=Fintype.card α
  have window (H : Nat) : ∃ d : Fin (C+1),0<d.val ∧ ∀ n≤H,s (n+d.val)=s n := by
    have make (a b : Nat) (lt : a<b) (cap : b≤C) (same : s (H+a)=s (H+b)) :
        ∃ d : Fin (C+1),0<d.val ∧ ∀ n≤H,s (n+d.val)=s n := by
      refine ⟨⟨b-a,by omega⟩,show 0<b-a by omega,?_⟩
      intro n near
      change s (n+(b-a))=s n
      apply propagate F s step _ _ (H+a-n)
      rwa [show n+(b-a)+(H+a-n)=H+b by omega,show n+(H+a-n)=H+a by omega,eq_comm]
    obtain ⟨a,b,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (C+1)=>s (H+i.val)) (by simp [C])
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact make a.val b.val lt (by omega) eq
    · exact make b.val a.val gt (by omega) eq.symm
  suffices good : ∃d : Fin (C+1),0<d.val ∧ ∀ n,s (n+d.val)=s n by
    obtain ⟨d,pos,eq⟩:=good
    exact ⟨d.val,pos,by have h:=d.isLt; dsimp [C] at h; omega,eq⟩
  by_contra! diverge
  let stop (d : Fin (C+1)) := if h : 0<d.val then (diverge d h).choose else 0
  let H:=Finset.univ.sup stop
  obtain ⟨d,pos,agrees⟩:=window H
  have small : stop d≤H := Finset.le_sup (Finset.mem_univ d)
  have choose_ : stop d=(diverge d pos).choose := dite_eq_left pos
  exact (diverge d pos).choose_spec (agrees _ (choose_ ▸ small))

-- At a black cell the right bit is masked. One temporal phase has three states.
private def code (c r : Bool) : Fin 3 := if c then 2 else if r then 1 else 0
private def west (now next : Fin 3) := code (xor (decide (next=2)) (decide (now≠0))) (decide (now=2))

/-- Temporal L-periodicity of the complete genuine driven eastern half forces
    pure spatial periodicity there, including the boundary at site zero, with
    a single spatial period at most 3^L for all times. -/
theorem eastern_cycle (u : Hist) (dyn : Driven u) (L : Nat) (positive : 0<L)
    (clock : ∀ t x,u (t+L) x=u t x) :
    ∃ S : Nat,0<S ∧ S≤3^L ∧ ∀ t x,u t (x+S)=u t x := by
  have phase (x t : Nat) : u (t%L) x=u t x :=
    Function.Periodic.map_mod_nat (f:=fun r=>u r x) (fun r=>clock r x) t
  let Word:=Fin L→Fin 3
  let col (x : Nat) (t : Fin L) := code (u t.val x) (u t.val (x+1))
  let F (w : Word) (t : Fin L) := west (w t) (w ⟨(t.val+1)%L,Nat.mod_lt _ positive⟩)
  have backward (x : Nat) : F (col (x+1))=col x := by
    funext t
    change west (code (u t.val (x+1)) (u t.val (x+2)))
      (code (u ((t.val+1)%L) (x+1)) (u ((t.val+1)%L) (x+2)))=code (u t.val x) (u t.val (x+1))
    rw [phase,phase,dyn t.val x]
    exact (by decide : ∀ a b c e : Bool,west (code b c) (code (rule a b c) e)=code a b) _ _ _ _
  obtain ⟨S,pos,cap,shift⟩:=reverse_cycle (α:=Word) F col backward
  refine ⟨S,pos,by simpa only [Word,Fintype.card_fun,Fintype.card_fin] using cap,?_⟩
  intro t x
  have h:=congrFun (shift x) (⟨t%L,Nat.mod_lt _ positive⟩ : Fin L)
  have dec (c r : Bool) : decide (code c r=2)=c := by cases c <;> cases r <;> decide
  have e:=congrArg (fun v : Fin 3=>decide (v=2)) h
  simpa only [col,dec,phase] using e

end Rule30Submission.ReturnGap
