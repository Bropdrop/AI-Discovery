import R031Fork

namespace Rule30Submission.PairTree
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission ReservoirCount RichReturn RecurrentComponent

/-- Both orientations are retained, so checking the list needs no ordering on words. -/
noncomputable def candidates (P : Nat) : Finset (Word (4*P) × Word (4*P)) := by
  classical
  exact Finset.univ.filter fun uv => uv.1≠uv.2 ∧
    shorten (by omega : 2*P≤4*P) uv.1=shorten (by omega : 2*P≤4*P) uv.2 ∧
    RichImage.popMark (4*P) (2*P) 0 uv.1

/-- Membership asks only for a distinct pair with a common black-containing prefix. -/
theorem mem_candidates (P : Nat) (u v : Word (4*P)) :
    (u,v) ∈ candidates P ↔ u≠v ∧
    shorten (by omega : 2*P≤4*P) u=shorten (by omega : 2*P≤4*P) v ∧
    RichImage.popMark (4*P) (2*P) 0 u := by
  classical
  simp [candidates]

/-- Even testing mutual reachability in *every* sound lifted graph adds no
condition to cofinal occurrence of the two coarse words on the same path. -/
theorem together_iff (N P W : Nat) (u v : Word W) :
    LiftedFork.Together N P W u v ↔ Cofinal (word N P W) u ∧ Cofinal (word N P W) v := by
  constructor
  · intro h
    obtain ⟨x,y,hx,hy,px,py,_⟩ := h W le_rfl (fun _ _ => True) (fun _ => trivial)
    have xeq : x=u := px
    have yeq : y=v := py
    exact ⟨xeq ▸ hx,yeq ▸ hy⟩
  · rintro ⟨hu,hv⟩ L le E path
    have coarse (w : Word W) (hw : Cofinal (word N P W) w) :
        ∃ x, Cofinal (word N P L) x ∧ shorten le x=w :=
      (cofinal_image (shorten le) (word N P L) w).mp hw
    obtain ⟨x,hx,px⟩ := coarse u hu
    obtain ⟨y,hy,py⟩ := coarse v hv
    obtain ⟨_,_,inside,_⟩ := component (word N P L) E path
    have a := inside x hx
    have b := inside y hy
    exact ⟨x,y,hx,hy,px,py,a.2.trans b.1,b.2.trans a.1⟩

/-- The earlier singleton collision theorem puts a cofinally occurring pair
inside this specific finite set. -/
theorem recurrent_candidate (N P : Nat) (pos : 0<P)
    (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ uv ∈ candidates P, Cofinal (word N P (4*P)) uv.1 ∧ Cofinal (word N P (4*P)) uv.2 := by
  obtain ⟨u,v,ne,same,black,_,recurs⟩ := LiftedFork.four_periods N P pos per
  exact ⟨(u,v),(mem_candidates P u v).2 ⟨ne,same,black⟩,(together_iff ..).1 recurs⟩

/-- A finite list and hereditary survival permit a single exclusion depth,
provided a finite exclusion has actually been proved for each member. -/
theorem common_cutoff {α : Type} (C : Finset α) (survives : α → Nat → Prop)
    (down : ∀ a {m n}, m≤n → survives a n → survives a m) :
    (∀ a ∈ C, ∃ n, ¬survives a n) ↔ ∃ n, ∀ a ∈ C, ¬survives a n := by
  classical
  constructor
  · intro h
    let bound (a : α) := if ha : a∈C then (h a ha).choose else 0
    refine ⟨C.sup bound,?_⟩
    intro a ha hn
    have le := Finset.le_sup (s:=C) (f:=bound) ha
    have hit : ¬survives a (bound a) := by simpa [bound,ha] using (h a ha).choose_spec
    exact hit (down a le hn)
  · rintro ⟨n,hn⟩ a ha
    exact ⟨n,hn a ha⟩

/-- Finite candidate aggregation alone cannot move the cutoff outside an
unbounded onset quantifier. Take one candidate surviving depths through N. -/
theorem onset_control : (∀ N : Nat, ∃ d : Nat, ¬d≤N) ∧
    ¬(∃ d : Nat, ∀ N : Nat, ¬d≤N) := by
  constructor
  · intro N
    exact ⟨N+1,by omega⟩
  · rintro ⟨d,h⟩
    exact h d le_rfl

end Rule30Submission.PairTree
