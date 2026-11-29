import ReturningObserver
import Mathlib.Logic.Relation

namespace Rule30Submission.RecurrentComponent
open Ruliology.CellularAutomata Rule30Jen
open Relation

/-- The two directed reachability tests defining a strongly connected component. -/
def Mutual {α : Type} (E : α → α → Prop) (x y : α) :=
  ReflTransGen E x y ∧ ReflTransGen E y x

def Cofinal {α : Type} (s : Nat → α) (x : α) := ∀ N, ∃ t ≥ N, s t=x

/-- Keep precisely the directed edges used arbitrarily late on this path. -/
def Live {α : Type} (s : Nat → α) (x y : α) :=
  Cofinal (fun t => (s t,s (t+1))) (x,y)

private theorem finite_tail {α : Type} [Finite α] (s : Nat → α) :
    ∃ A, ∀ t ≥ A, Cofinal s (s t) := by
  classical
  let _ := Fintype.ofFinite α
  let last (x : α) := if h : ∃ N, ∀ n ≥ N, s n ≠ x then h.choose else 0
  refine ⟨Finset.univ.sup last, ?_⟩
  intro t ht L
  by_contra! gone
  have ex : ∃ N, ∀ n ≥ N, s n ≠ s t := ⟨L,gone⟩
  have hle : last (s t)≤t := (Finset.le_sup (f:=last) (Finset.mem_univ (s t))).trans ht
  have eqn : last (s t)=ex.choose := dite_eq_left ex
  exact ex.choose_spec t (eqn ▸ hle) rfl

private theorem ends {α : Type} {s : Nat → α} {x y : α} (edge : Live s x y) :
    Cofinal s x ∧ Cofinal s y := by
  constructor <;> intro N
  · obtain ⟨t,ht,e⟩ := edge N
    exact ⟨t,ht,congrArg Prod.fst e⟩
  · obtain ⟨t,ht,e⟩ := edge N
    exact ⟨t+1,by omega,congrArg Prod.snd e⟩

private theorem segment {α : Type} (s : Nat → α) {E : α → α → Prop} {A i j : Nat}
    (late : ∀ t ≥ A, E (s t) (s (t+1))) (hi : A ≤ i) (hij : i ≤ j) :
    ReflTransGen E (s i) (s j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => exact .refl
  | succ n ih => exact .tail (ih (by omega)) (late (i+n) (by omega))

/-- The cofinal vertices are exactly one SCC even after all edges with only
    finitely many actual occurrences have been deleted. Every late step stays
    inside that SCC and itself recurs arbitrarily late. -/
theorem exact_tail {α : Type} [Finite α] (s : Nat → α) :
    ∃ A, Cofinal s (s A) ∧
      (∀ t ≥ A, Live s (s t) (s (t+1))) ∧
      (∀ x, Cofinal s x ↔ Mutual (Live s) (s A) x) := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨A,tail⟩ := finite_tail (fun t => (s t,s (t+1)))
  have steps (t : Nat) (ht : A≤t) : Live s (s t) (s (t+1)) := tail t ht
  have base := (ends (steps A le_rfl)).1
  refine ⟨A,base,steps,?_⟩
  intro x
  constructor
  · intro often
    obtain ⟨t,ht,eq⟩ := often A
    obtain ⟨r,hr,back⟩ := base t
    refine ⟨eq ▸ segment s steps le_rfl ht,?_⟩
    rw [←eq]
    exact back ▸ segment s steps ht hr
  · intro m
    rcases m.1 with _ | ⟨_,e⟩
    · exact base
    · exact (ends e).2

/-- Projection between observer graphs preserves membership in the same SCC. -/
theorem project {α β : Type} (p : α → β) {E : α → α → Prop} {F : β → β → Prop}
    (maps : ∀ a b, E a b → F (p a) (p b)) {x y : α} (h : Mutual E x y) :
    Mutual F (p x) (p y) :=
  ⟨ReflTransGen.lift p maps x y h.1,ReflTransGen.lift p maps y x h.2⟩

/-- Deleting a coordinate still maps each cofinally traversed edge to a
    cofinally traversed edge of the projected path. -/
theorem project_live {α β : Type} (p : α → β) (s : Nat → α) {x y : α}
    (h : Mutual (Live s) x y) : Mutual (Live (p ∘ s)) (p x) (p y) := by
  apply project p _ h
  intro a b edge N
  obtain ⟨t,ht,e⟩ := edge N
  exact ⟨t,ht,congrArg (fun z : α × α => (p z.1,p z.2)) e⟩

/-- A recurrent coarse state has a recurrent fine lift. Finiteness is needed
    in this direction: take one coarse occurrence beyond the fine tail cutoff. -/
theorem cofinal_image {α β : Type} [Finite α] (p : α → β) (s : Nat → α) (y : β) :
    Cofinal (p ∘ s) y ↔ ∃ x, Cofinal s x ∧ p x=y := by
  constructor
  · intro coarse
    obtain ⟨A,tail⟩ := finite_tail s
    obtain ⟨t,ht,eq⟩ := coarse A
    exact ⟨s t,tail t ht,eq⟩
  · rintro ⟨x,fine,rfl⟩ N
    obtain ⟨t,ht,eq⟩ := fine N
    exact ⟨t,ht,congrArg p eq⟩

/-- The coarse recurrent edge set is exactly the image of the fine recurrent
    edge set. It is not necessary to lift unrelated coarse graph edges. -/
theorem live_image {α β : Type} [Finite α] (p : α → β) (s : Nat → α) (a b : β) :
    Live (p ∘ s) a b ↔ ∃ x y, Live s x y ∧ p x=a ∧ p y=b := by
  classical
  let _ := Fintype.ofFinite α
  let e (t : Nat) := (s t,s (t+1))
  let f (z : α × α) := (p z.1,p z.2)
  change Cofinal (f ∘ e) (a,b) ↔ _
  rw [cofinal_image]
  constructor
  · rintro ⟨⟨x,y⟩,often,eq⟩
    exact ⟨x,y,often,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨x,y,often,px,py⟩
    exact ⟨(x,y),often,Prod.ext px py⟩

private theorem ambient {α : Type} {s : Nat → α} {E : α → α → Prop}
    (path : ∀ t, E (s t) (s (t+1))) {x y : α} (h : Mutual (Live s) x y) :
    Mutual E x y := by
  apply project id _ h
  intro a b live
  obtain ⟨t,_,e⟩ := live 0
  change E a b
  have l : s t=a := congrArg Prod.fst e
  have r : s (t+1)=b := congrArg Prod.snd e
  exact l ▸ r ▸ path t

/-- Localization in the given graph holds independently of any output. -/
theorem component {α : Type} [Finite α] (s : Nat → α) (E : α → α → Prop)
    (path : ∀ t, E (s t) (s (t+1))) :
    ∃ A, Cofinal s (s A) ∧ (∀ x, Cofinal s x → Mutual E (s A) x) ∧
      ∀ t ≥ A, Mutual E (s A) (s t) := by
  obtain ⟨A,base,steps,scc⟩ := exact_tail s
  have all_ (x : α) (often : Cofinal s x) := ambient path ((scc x).1 often)
  exact ⟨A,base,all_,fun t ht => all_ _ (ends (steps t ht)).1⟩

/-- For any prescribed finite observer graph containing the actual path, a
    single component contains every cofinal vertex, all sufficiently late
    actual vertices, and two incompatible actual return walks beyond any
    requested onset. The walks use only cofinally traversed edges. -/
theorem localized_returns {α : Type} [Finite α] (s : Nat → α) (E : α → α → Prop)
    (path : ∀ t, E (s t) (s (t+1))) (mask : Nat → Bool)
    (aper : ¬ EventuallyPeriodic mask) :
    ∃ A, Cofinal s (s A) ∧ (∀ x, Cofinal s x → Mutual E (s A) x) ∧
      (∀ t ≥ A, Mutual E (s A) (s t)) ∧
      ∀ H, ∃ t q h n : Nat, H≤t ∧ A≤t ∧ 0<q ∧ q≤n ∧ n<h ∧
        s (t+q)=s t ∧ s (t+h)=s t ∧ mask (t+n)≠mask (t+n%q) ∧
        (∀ i≤h, Mutual (Live s) (s A) (s (t+i))) ∧
        (∀ i<h, Live s (s (t+i)) (s (t+i+1))) := by
  obtain ⟨A,base,steps,scc⟩ := exact_tail s
  have all_ (x : α) (often : Cofinal s x) := ambient path ((scc x).1 often)
  refine ⟨A,base,all_,fun t ht => all_ _ (ends (steps t ht)).1,?_⟩
  intro H
  obtain ⟨t,q,h,n,ht,hq,qn,nh,sq,sh,bad⟩ :=
    ReturningObserver.incompatible_returns s mask aper (max A H)
  exact ⟨t,q,h,n,by omega,by omega,hq,qn,nh,sq,sh,bad,
    fun i _ => (scc _).1 (ends (steps (t+i) (by omega))).1,
    fun i _ => steps (t+i) (by omega)⟩

end Rule30Submission.RecurrentComponent
