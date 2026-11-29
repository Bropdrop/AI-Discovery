import EpochBoundary
import Sieve

namespace Rule30Submission.EpochThreshold
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.NestSlice
open Rule30Submission.EpochBoundary

def input (u : Nat→Field) (C q s : Nat) (x : Int) :=
  if |x|≤(s:Int) then productAt u (C-q+s) x else false

def score (u : Nat→Field) (C q : Nat) := response (input u C q) q 0 0

private theorem quiet (q : Nat) (t : Nat) (x : Int) :
    response (fun _ _=>false) q t x=false := by
  induction q using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more _ ih jh => simp [response,ih,jh]

private theorem frontier (q r : Nat) (pos : 0<r) (room : r≤q) :
    response (pulse (q-r) ((r:Int)-1)) q 0 0=true := by
  have rad : ((r:Int)-1).natAbs=r-1 := by omega
  have e := Sieve.impulse q 0 (q-r) ((r:Int)-1) (by omega)
  rw [Nat.zero_add,rad,show q-(r-1)=q-r+1 by omega,Sieve.last_weight] at e
  cases a : response (pulse (q-r) ((r:Int)-1)) q 0 0 <;> simp_all [MovingEval.bit]

private theorem sum_field (u v : Nat→Field) (C q : Nat) :
    xor (score u C q) (score v C q)=
      response (fun s=>add (input u C q s) (input v C q s)) q 0 0 :=
  (Region.linear _ _ _ _ _).symm

theorem read_hot {u v : Nat→Field} (fu : Film u) (fv : Film v) {C N r : Nat}
    {z : Int} (room : N≤C) (same : Same u v C N) (hot : Hot u v C N r z) :
    ∀ q≤N, xor (score u C q) (score v C q)=decide (2*r≤q+1) := by
  have location : z=(r:Int)-1 := by
    by_contra h
    obtain ⟨pos,b,lo,hi,diff⟩:=hot
    have e:=same r b z lo hi; have f:=same r b (z+1) (by omega) (by omega)
    exact diff (by simp [productAt,e,f])
  subst z
  intro q hq
  rw [sum_field]
  let delta (s : Nat) (x : Int):=add (input u C q s) (input v C q s) x
  have bound (s : Nat) (y : Int) (lo : y+s<q) (hi : -y+s<q) (light : delta s y=true) :
      q-s=r ∧ y=(r:Int)-1 ∧ |y|≤(s:Int) := by
    have age : C-q+s=C-(q-s) := by omega
    by_cases m : |y|≤(s:Int)
    · have changed : productAt u (C-(q-s)) y≠productAt v (C-(q-s)) y := by
        by_contra e
        simp [delta,input,add,m,age,e] at light
      have hit : Hot u v C N (q-s) y := ⟨by omega,by omega,by omega,by omega,changed⟩
      obtain ⟨a,b⟩:=unique_source fu fv room same hit hot
      exact ⟨a,b,m⟩
    · simp [delta,input,add,m] at light
  by_cases include_ : 2*r≤q+1
  · rw [decide_eq_true include_]
    have applyPulse : response delta q 0 0=response (pulse (q-r) ((r:Int)-1)) q 0 0 := by
      apply Interior.causal
      intro s y lo hi
      simp only [Nat.zero_add] at *
      by_cases v₁ : delta s y=true
      · obtain ⟨a,b,_⟩:=bound s y (by omega) (by omega) v₁
        rw [v₁]; simp [pulse,b,show s=q-r by omega]
      · have off : ¬(s=q-r ∧ y=(r:Int)-1) := by
          rintro ⟨a,b⟩
          subst s; subst y
          have mask_ : |(r:Int)-1|≤(q-r:Nat) := by rw [abs_le]; have := hot.1; omega
          have age : C-q+(q-r)=C-r := by have := hot.1; omega
          have non := hot.2.2.2.2
          have lit := (by decide : ∀ a b : Bool, a≠b → xor a b=true) _ _ non
          apply v₁
          simpa only [delta,input,add,ite_eq_left mask_,age] using lit
        have dead : delta s y=false := by cases h : delta s y <;> simp_all only [not_true_eq_false]
        rw [dead]
        by_cases a : s=q-r
        · have notY : y≠(r:Int)-1 := fun h=>off ⟨a,h⟩
          simp [pulse,notY]
        · simp [pulse,a]
    exact applyPulse.trans (frontier q r hot.1 (by have := hot.1; omega))
  · rw [decide_eq_false include_]
    have zero : response delta q 0 0=response (fun _ _=>false) q 0 0 := by
      apply Interior.causal
      intro s y lo hi
      rw [Nat.zero_add]
      cases h : delta s y with
      | false => rfl
      | true =>
        obtain ⟨a,b,m⟩:=bound s y (by omega) (by omega) h
        rw [abs_le] at m
        have := hot.1
        omega
    exact zero.trans (quiet _ _ _)

/-- For every co-terminal horizon, the full vector of readout differences
    is zero or is a single threshold in the width. This holds simultaneously
    over all integer widths from zero through N. -/
theorem threshold {u v : Nat→Field} (fu : Film u) (fv : Film v) (C N : Nat)
    (room : N≤C) (same : Same u v C N) :
    (∀ q≤N, score u C q=score v C q) ∨
    ∃ r, 0<r ∧ r≤N ∧ ∀ q≤N, xor (score u C q) (score v C q)=decide (2*r≤q+1) := by
  classical
  by_cases exists_hot : ∃ r x, Hot u v C N r x
  · obtain ⟨r,z,hot⟩:=exists_hot
    exact Or.inr ⟨r,hot.1,hot.2.1,read_hot fu fv room same hot⟩
  · left
    intro q hq
    apply Interior.causal
    intro s y lo hi
    simp only [Nat.zero_add,input]
    by_cases m : |y|≤(s:Int)
    · rw [ite_eq_left m,ite_eq_left m]
      by_contra e
      have age : C-q+s=C-(q-s) := by omega
      rw [age] at e
      exact exists_hot ⟨q-s,y,by exact ⟨by omega,by omega,by omega,by omega,e⟩⟩
    · simp [m]

end Rule30Submission.EpochThreshold
