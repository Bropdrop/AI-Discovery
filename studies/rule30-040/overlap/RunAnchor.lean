import Mathlib.Tactic
import Ruliology.CellularAutomata.Rule30MaskedJen

namespace Rule30Submission.RunAnchor
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

/-- The half-open interval between two switch positions. -/
def between (a b t : Nat) : Prop := (a≤t ∧ t<b) ∨ (b≤t ∧ t<a)

private theorem endpoints {a b l h L : Nat} (ha : a≤L) (hb : b≤L)
    (hl : l<h) (hh : h≤L) (eq : ∀ t<L, between a b t ↔ l≤t ∧ t<h) :
    (a=l ∧ b=h) ∨ (b=l ∧ a=h) := by
  have E:=eq l (by omega)
  have U:=eq (h-1) (by omega)
  have X:=eq a
  have Y:=eq b
  have X':=eq (a-1)
  have Y':=eq (b-1)
  unfold between at *
  omega

instance (a b t : Nat) : Decidable (between a b t) := by unfold between; infer_instance

/-- All pairwise western disagreement words have one simultaneous realization
by white-run thresholds, modulo the common next-center bit at each tick. -/
def simultaneous {I : Type} (w : I→Nat→Bool) (L : Nat) : Prop :=
  ∃ s : I→Nat, (∀ i,s i≤L) ∧ ∀ i j t, t<L →
    (w i t≠w j t ↔ between (s i) (s j) t)

/-- If a reference discrepancy word is nonempty its two endpoints are
the only possible values of the shared reference switch time. -/
def permits {I : Type} (l h : I→Nat) (i : I) (b : Nat) : Prop :=
  l i = h i ∨ b = l i ∨ b = h i

instance {I : Type} (l h : I→Nat) (i : I) (b : Nat) : Decidable (permits l h i b) := by unfold permits; infer_instance

private theorem transfer (a b c : Bool) (i j k t : Nat)
    (u : a≠c ↔ between i k t) (v : b≠c ↔ between j k t) :
    a≠b ↔ between i j t := by
  unfold between at *
  cases a <;> cases b <;> cases c <;> simp at * <;> omega

theorem star {I : Type} (w : I→Nat→Bool) (o : I) (l h : I→Nat) (L : Nat)
    (order : ∀ i,l i≤h i) (cap : ∀ i,h i≤L)
    (data_ : ∀ i t,t<L → (w i t≠w o t ↔ l i≤t ∧ t<h i)) :
    simultaneous w L ↔ ∃ b≤L, ∀ i, permits l h i b := by
  constructor
  · rintro ⟨s,hs,agree⟩
    refine ⟨s o,hs o,fun i=>?_⟩
    by_cases flat : l i=h i
    · exact Or.inl flat
    have pair:=endpoints (hs i) (hs o) (lt_of_le_of_ne (order i) flat) (cap i)
      (fun t ht=>(agree i o t ht).symm.trans (data_ i t ht))
    unfold permits
    tauto
  · rintro ⟨b,hb,common⟩
    let s (i : I) := if l i=h i then b else if b=l i then h i else l i
    have pointwise (i : I) (t : Nat) (ht : t<L) :
        (w i t≠w o t ↔ between (s i) b t) := by
      rw [data_ i t ht]
      have p:=common i
      have ord:=order i
      unfold permits at p
      unfold s between
      split_ifs <;> omega
    refine ⟨s,fun i=>?_,fun i j t ht=>?_⟩
    · have :=cap i
      have :=order i
      unfold s
      split_ifs <;> omega
    · have A:=pointwise i t ht
      have B:=pointwise j t ht
      exact transfer _ _ _ _ _ _ _ A B

/-- A family of unrestricted or two-point endpoint constraints has a common
anchor as soon as every triple admits one, even for infinitely many epochs. -/
theorem triple {I : Type} (l h : I→Nat) (L : Nat) :
    (∃ b≤L,∀ i, permits l h i b) ↔
      ∀ i j k,∃ b≤L,permits l h i b ∧ permits l h j b ∧ permits l h k b := by
  constructor
  · rintro ⟨b,le,ok⟩ i j k
    exact ⟨b,le,ok i,ok j,ok k⟩
  · intro triples
    by_cases flat : ∀ i,l i=h i
    · exact ⟨0,Nat.zero_le _,fun i=>Or.inl (flat i)⟩
    push Not at flat
    obtain ⟨x,hx⟩:=flat
    by_contra! none_
    have lb : ∃ i, ¬ permits l h i (l x) ∨ L<l x := by
      by_cases B : l x≤L
      · obtain ⟨i,hi⟩:=none_ (l x) B
        exact ⟨i,Or.inl hi⟩
      · exact ⟨x,Or.inr (by omega)⟩
    have ub : ∃ i, ¬ permits l h i (h x) ∨ L<h x := by
      by_cases B : h x≤L
      · obtain ⟨i,hi⟩:=none_ (h x) B
        exact ⟨i,Or.inl hi⟩
      · exact ⟨x,Or.inr (by omega)⟩
    obtain ⟨i,ui⟩:=lb
    obtain ⟨j,uj⟩:=ub
    obtain ⟨b,B,p,q,r⟩:=triples x i j
    rcases p with eq | p | p
    · exact hx eq
    · subst b; rcases ui with no|bad; exact no q; omega
    · subst b; rcases uj with no|bad; exact no r; omega

/-- Once the reference discrepancy supports have been identified, three
other epochs suffice to certify every obstruction to joint synchronization. -/
theorem four_epoch {I : Type} (w : I→Nat→Bool) (o : I) (l h : I→Nat) (L : Nat)
    (order : ∀ i,l i≤h i) (cap : ∀ i,h i≤L)
    (data_ : ∀ i t,t<L → (w i t≠w o t ↔ l i≤t ∧ t<h i)) :
    simultaneous w L ↔ ∀ i j k,∃ b≤L,
      permits l h i b ∧ permits l h j b ∧ permits l h k b :=
  (star w o l h L order cap data_).trans (triple l h L)

private theorem physical_switch (a L : Nat) (white : ∀ t<L,cell (a+t) 0=false) :
    ∃ s≤L,∀ t<L,(cell (a+t) 1=true ↔ s≤t) := by
  let event (t : Nat) := t=L ∨ cell (a+t) 1=true
  have ex : ∃ t,event t := ⟨L,Or.inl rfl⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (Or.inl rfl : event L),fun t small=>?_⟩
  constructor
  · exact fun on=>Nat.find_min' ex (Or.inr on : event t)
  · intro before
    have S:=Nat.find_spec ex
    rcases S with final | on
    · omega
    induction t, before using Nat.le_induction with
    | base => exact on
    | succ t le ih =>
      have prev:=ih (by omega)
      change rule (cell (a+t) 0) (cell (a+t) 1) (cell (a+t) 2)=true
      rw [white t (by omega),prev];rfl

/-- Exact singleton dynamics, for any family of ages sharing a white run
and its next center value. The common bit on the last update may be black. -/
theorem physical {I : Type} (age : I→Nat) (L : Nat)
    (white : ∀ i t,t<L → cell (age i+t) 0=false)
    (next : ∀ i j t,t<L → cell (age i+t+1) 0=cell (age j+t+1) 0) :
    simultaneous (fun i t=>cell (age i+t) (-1)) L := by
  classical
  choose s cap spec using fun i=>physical_switch (age i) L (white i)
  refine ⟨s,cap,fun i j t ht=>?_⟩
  have A:=spec i t ht
  have B:=spec j t ht
  have left := left_of_white (age i+t) 0 (white i t ht)
  have right := left_of_white (age j+t) 0 (white j t ht)
  simp only [Int.zero_sub,Int.zero_add] at left right
  change cell (age i+t) (-1)≠cell (age j+t) (-1) ↔ _
  rw [left,right,next i j t ht]
  have bits (x y u : Bool) (m n : Nat) (ax : x=true ↔ m≤t) (ay : y=true ↔ n≤t) :
      xor u x≠xor u y ↔ between m n t := by
    unfold between
    cases x <;> cases y <;> cases u <;> simp at * <;> omega
  exact bits _ _ _ _ _ A B

/-- All six pairs of four binary width-two profiles have interval-shaped
discrepancies. Joint realization still fails: the reference endpoints form
the triangle {0,1}, {0,2}, {1,2}. -/
theorem triangle_control :
    let w (i : Fin 4) (t : Nat) := if t=0 then decide (i=1 ∨ i=2)
      else decide (i=2 ∨ i=3)
    (∀ i j : Fin 4,∃ a b : Fin 3, ∀ t : Fin 2,
      (w i t≠w j t ↔ between a b t)) ∧ ¬ simultaneous w 2 := by
  dsimp only
  constructor
  · decide
  · intro sync
    let w (i : Fin 4) (t : Nat) := if t=0 then decide (i=1 ∨ i=2)
      else decide (i=2 ∨ i=3)
    let lo : Fin 4 → Nat := ![0,0,0,1]
    let hi : Fin 4 → Nat := ![0,1,2,2]
    have supports : ∀ i : Fin 4,∀ t : Fin 2, (w i t≠w 0 t ↔ lo i≤t.val ∧ t.val<hi i) := by decide
    have obligation := (four_epoch w 0 lo hi 2 (by decide) (by decide)
      (fun i t ht=>supports i ⟨t,ht⟩)).mp sync 1 2 3
    obtain ⟨b,small,one,two,three⟩:=obligation
    interval_cases b <;> revert one two three <;> decide

end Rule30Submission.RunAnchor
