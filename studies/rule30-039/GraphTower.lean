import GraphNecessary
import Mathlib.Logic.Relation

namespace Rule30Submission.GraphTower
open GraphLock Relation

/-- A finite-age counter since the last black tick, with saturation at n+1. -/
abbrev State (n : Nat) := Fin (n+2)

def top (n : Nat) : State n := ⟨n+1, by omega⟩
def start (n : Nat) : State n := ⟨0,by omega⟩
def rise {n : Nat} (x : State n) (t : Nat) : State n :=
  ⟨min (n+1) (x.val+t),by omega⟩
def edge (n : Nat) (x y : State n) : Prop :=
  y=rise x 1 ∨ (x=top n ∧ y=start n)
def bit {n : Nat} (x : State n) : Bool := decide (x.val=0)
def clip (n : Nat) {m : Nat} (x : State m) : State n := ⟨min (n+1) x.val, by omega⟩

private theorem rise_zero {n : Nat} (x : State n) : rise x 0=x := by
  apply Fin.ext
  change min (n+1) (x.val+0)=x.val
  have := x.isLt; omega

private theorem rise_succ {n : Nat} (x : State n) (t : Nat) : rise x (t+1)=rise (rise x t) 1 := by
  apply Fin.ext; change min (n+1) (x.val+(t+1))=min (n+1) (min (n+1) (x.val+t)+1)
  omega

private theorem rise_reach {n : Nat} (x : State n) (t : Nat) :
    ReflTransGen (edge n) x (rise x t) := by
  induction t with
  | zero => rw [rise_zero]
  | succ t ih => exact .tail ih (Or.inl (rise_succ x t))

/-- Each entire level is its single strongly connected component. -/
theorem connected (n : Nat) (x y : State n) : ReflTransGen (edge n) x y := by
  have a : rise x (n+1)=top n := by apply Fin.ext; change min (n+1) (x.val+(n+1))=n+1; omega
  have b : rise (start n) y.val=y := by
    apply Fin.ext; change min (n+1) (0+y.val)=y.val; have := y.isLt; omega
  have reset : ReflTransGen (edge n) (top n) (start n) := .single (Or.inr ⟨rfl,rfl⟩)
  exact (a ▸ rise_reach x (n+1)).trans (reset.trans (b ▸ rise_reach (start n) y.val))

/-- These maps form a genuine inverse system. -/
theorem project_id (n : Nat) (x : State n) : clip n x=x := by
  apply Fin.ext; change min (n+1) x.val=x.val; have := x.isLt; omega

theorem project_compose {n m k : Nat} (le : n≤m) (x : State k) : clip n (clip m x)=clip n x := by
  apply Fin.ext; change min (n+1) (min (m+1) x.val)=min (n+1) x.val; omega

/-- Saturating a larger counter preserves the Boolean observation. -/
theorem project_label (n m : Nat) (x : State m) : bit (clip n x)=bit x := by
  simp [bit,clip]

private theorem clip_rise {n m : Nat} (le : n≤m) (x : State m) : clip n (rise x 1)=rise (clip n x) 1 := by
  apply Fin.ext; change min (n+1) (min (m+1) (x.val+1))=min (n+1) (min (n+1) x.val+1); omega

private theorem clip_top {n m : Nat} (le : n≤m) : clip n (top m)=top n := by
  apply Fin.ext; change min (n+1) (m+1)=n+1; omega

/-- Every edge projects to an edge at each shallower level. -/
theorem project_edge {n m : Nat} (le : n≤m) {x y : State m} (h : edge m x y) :
    edge n (clip n x) (clip n y) := by
  rcases h with rfl|⟨rfl,rfl⟩
  · exact Or.inl (clip_rise le x)
  · exact Or.inr ⟨clip_top le, by rfl⟩

/-- The vertex map is surjective, including saturated states. -/
theorem onto_vertex {n m : Nat} (le : n≤m) (x : State n) : ∃ y : State m, clip n y=x := by
  let y : State m := ⟨x.val,by have:=x.isLt;omega⟩
  refine ⟨y,Fin.ext ?_⟩
  change min (n+1) x.val=x.val
  have:=x.isLt;omega

/-- Every individual edge also has a physical lift to any larger level of
this abstract tower. Consecutive edge lifts may require different endpoints. -/
theorem onto_edge {n m : Nat} (le : n≤m) {x y : State n} (h : edge n x y) :
    ∃ a b : State m, edge m a b ∧ clip n a=x ∧ clip n b=y := by
  rcases h with rfl|⟨rfl,rfl⟩
  · obtain ⟨a,left⟩:=onto_vertex le x
    exact ⟨a,rise a 1,Or.inl rfl,left,(clip_rise le a).trans (congrArg (fun z=>rise z 1) left)⟩
  · exact ⟨top m,start m,Or.inr ⟨rfl,rfl⟩,clip_top le,rfl⟩

private def pulse (n t : Nat) : State n := if t=0 then top n else rise (start n) (t-1)

/-- At every finite level a loop that waits at saturation and an equal-length
loop that emits a single pulse disagree at index one. -/
theorem branches (n : Nat) : ¬Lock (edge n) bit := by
  intro lock
  have quiet : Loop (edge n) (top n) (n+2) (fun _=>top n) := by
    refine ⟨rfl,rfl,fun i _=>Or.inl (Fin.ext ?_)⟩
    change n+1=min (n+1) (n+1+1);omega
  have burst : Loop (edge n) (top n) (n+2) (pulse n) := by
    refine ⟨by simp [pulse],?_,?_⟩
    · apply Fin.ext; simp [pulse,rise,top,start]
    · intro i _
      cases i with
      | zero => exact Or.inr ⟨by simp [pulse],by simp [pulse,rise_zero]⟩
      | succ i => exact Or.inl (by simpa [pulse] using rise_succ (start n) i)
  have equal := necessary (edge n) bit lock _ _ _ _ quiet burst 1 (by omega)
  simp [pulse,rise_zero,bit,top,start] at equal

private theorem fresh {n : Nat} (q : Nat→State n) (path : ∀ i, edge n (q i) (q (i+1)))
    (a : Nat) (hit : bit (q a)=true) (i : Nat) (small : i≤n+1) :
    (q (a+i)).val=i := by
  induction i with
  | zero => simpa [bit] using hit
  | succ i ih =>
    have old := ih (by omega)
    obtain next|⟨full,_⟩ := path (a+i)
    · change (q (a+i+1)).val=i+1
      rw [next];change min (n+1) ((q (a+i)).val+1)=i+1;omega
    · have eq := congrArg Fin.val full
      change (q (a+i)).val=n+1 at eq
      omega

/-- Even the intersection of the projected label languages, without asking
for any compatible states, permits at most one black emission in total. -/
theorem at_most_one (f : Nat→Bool) (all_levels : ∀ n,∃ q : Nat→State n,
    (∀ i,edge n (q i) (q (i+1))) ∧ ∀ i,bit (q i)=f i) (a b : Nat) (less : a<b)
    (hit : f a=true) : f b=false := by
  obtain ⟨q,path,lab⟩:=all_levels b
  have val:=fresh q path a ((lab a).trans hit) (b-a) (by omega)
  rw [show a+(b-a)=b by omega] at val
  rw [←lab,bit,val]; simp [Nat.ne_of_gt (show 0<b-a by omega)]

/-- Every common infinite observation, hence every observation of any inverse
limit execution, is eventually constant although every finite SCC branches. -/
theorem eventually_white (f : Nat→Bool) (all_levels : ∀ n,∃ q : Nat→State n,
    (∀ i,edge n (q i) (q (i+1))) ∧ ∀ i,bit (q i)=f i) :
    ∃ T,∀ t,T≤t → f t=false := by
  by_cases some : ∃a,f a=true
  · obtain ⟨a,on⟩:=some
    exact ⟨a+1,fun t ht=>at_most_one f all_levels a t (by omega) on⟩
  · push Not at some
    exact ⟨0,fun t _=>by simpa using some t⟩

end Rule30Submission.GraphTower
