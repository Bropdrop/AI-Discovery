import R037
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Rule30Submission.Fiber
open Function

variable {α : Type*}

def Unique (F : α → α) (x : α) : Prop := ∀ a b, F a=x → F b=x → a=b
def Binary (F : α → α) (x : α) : Prop :=
  ∀ a b c, F a=x → F b=x → F c=x → a=b ∨ a=c ∨ b=c

/-- A finite set of exactly the ancestors at the specified depth. -/
def Counts (F : α → α) (n : Nat) (x : α) (bound : Nat) : Prop :=
  ∃ A : Finset α, A.card ≤ bound ∧ ∀ z, z∈A ↔ (F^[n]) z=x

private theorem monotone {F : α→α} {n m k x} (h : Counts F n x m) (le : m≤k) :
    Counts F n x k := by
  obtain ⟨A,c,a⟩ := h
  exact ⟨A,c.trans le,a⟩

private theorem zero (F : α→α) (x : α) : Counts F 0 x 1 := by
  classical
  exact ⟨{x},by simp,by simp⟩

private theorem one {F : α→α} {x : α} (h : Unique F x) : Counts F 1 x 1 := by
  classical
  by_cases e : ∃a,F a=x
  · obtain ⟨a,ha⟩ := e
    exact ⟨{a},by simp,fun z=>by simpa using (show z=a ↔ F z=x from ⟨fun q=>q ▸ ha,fun q=>h z a q ha⟩)⟩
  · exact ⟨∅,by simp,fun z=>by simp [show F z≠x from fun q=>e ⟨z,q⟩]⟩

private theorem two {F : α→α} {x : α} (h : Binary F x) : Counts F 1 x 2 := by
  classical
  by_cases e : Unique F x
  · exact monotone (one e) (by decide)
  unfold Unique at e
  push Not at e
  obtain ⟨a,b,ha,hb,ne⟩:=e
  refine ⟨{a,b},Finset.card_le_two,fun z=>?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton,Function.iterate_one]
  constructor
  · rintro (rfl|rfl) <;> assumption
  · intro hz
    exact (h z a b hz ha hb).elim Or.inl (fun q=>Or.inr (q.resolve_right ne))

private theorem compose {F : α→α} {x : α} {n m B C : Nat}
    (head : Counts F n x B) (tail_ : ∀ y,(F^[n]) y=x → Counts F m y C) :
    Counts F (n+m) x (B*C) := by
  classical
  obtain ⟨A,count,exact_⟩:=head
  let pieces (y : α) := if ok : (F^[n]) y=x then (tail_ y ok).choose else ∅
  have spec (y : α) (ok : y∈A) : (pieces y).card≤C ∧ ∀ z,z∈pieces y ↔ (F^[m]) z=y := by
    have q:=(exact_ y).mp ok
    simp only [pieces,dite_eq_left q]
    exact (tail_ y q).choose_spec
  refine ⟨A.biUnion pieces,?_,fun z=>?_⟩
  · calc
      (A.biUnion pieces).card ≤ ∑ y∈A,(pieces y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y∈A,C := Finset.sum_le_sum (fun y ok=>(spec y ok).1)
      _ = A.card*C := by simp
      _ ≤ B*C := Nat.mul_le_mul_right C count
  · rw [Finset.mem_biUnion,Function.iterate_add_apply]
    constructor
    · rintro ⟨y,ok,belongs⟩
      rw [((spec y ok).2 z).mp belongs]
      exact (exact_ y).mp ok
    · intro h
      have ok:=(exact_ _).mpr h
      exact ⟨_,ok,((spec _ ok).2 z).mpr rfl⟩

private theorem inherited {F : α→α} {G : α→Prop} (closed : ∀ x,G (F x) → G x)
    (n : Nat) (y : α) (ok : G ((F^[n]) y)) : G y := by
  induction n generalizing y with
  | zero => exact ok
  | succ n ih => exact closed y (ih (F y) ok)

private theorem crude {F : α→α} {G : α→Prop} (closed : ∀ x,G (F x) → G x)
    (binary : ∀ x,G x → Binary F x) (n : Nat) (x : α) (ok : G x) :
    Counts F n x (2^n) := by
  induction n generalizing x with
  | zero => simpa using zero F x
  | succ n ih =>
    have q:=compose (two (binary x ok)) (m:=n) (C:=2^n)
      (fun y e=>ih y (closed y (by change F y=x at e; rw [e]; exact ok) ))
    simpa only [Nat.add_comm 1 n,Nat.pow_succ,Nat.mul_comm 2] using q

/-- A unique-parent output can occur at a different place on each branch. -/
private def Hits (F : α→α) (n : Nat) (x : α) :=
  ∀ v,(F^[n]) v=x → ∃ k<n,Unique F ((F^[k+1]) v)

private theorem discount {F : α→α} {G : α→Prop} (closed : ∀ x,G (F x) → G x)
    (binary : ∀ x,G x → Binary F x) (n : Nat) (x : α) (ok : G x)
    (hits : Hits F (n+1) x) : Counts F (n+1) x (2^n) := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases p : Unique F x
    · exact one p
    · exfalso
      apply p
      intro a b ha hb
      obtain ⟨k,cap,u⟩:=hits a ha
      have : k=0 := by omega
      subst k
      change Unique F (F a) at u
      rw [ha] at u
      exact u a b ha hb
  | succ n ih =>
    by_cases p : Unique F x
    · have q:=compose (one p) (m:=n+1) (C:=2^(n+1))
        (fun y e=>crude closed binary _ y (closed y (by change F y=x at e; rw [e]; exact ok)))
      simpa [Nat.add_comm 1] using q
    · have next (y : α) (e : F y=x) : Hits F (n+1) y := by
        intro v path
        have end_ : (F^[n+1+1]) v=x := by rw [Function.iterate_succ_apply',path,e]
        obtain ⟨k,cap,u⟩:=hits v end_
        refine ⟨k,?_,u⟩
        by_contra! high
        have : k=n+1 := by omega
        subst k
        rw [end_] at u
        exact p u
      have q:=compose (two (binary x ok)) (m:=n+1) (C:=2^n)
        (fun y e=>ih y (closed y (by change F y=x at e; rw [e]; exact ok)) (next y e))
      simpa only [Nat.add_comm 1 (n+1),Nat.pow_succ,Nat.mul_comm 2] using q

/-- For each block of five inverse steps, a unique-parent output anywhere
on each genuine path saves one full binary choice. The residual r steps
need no reset. Only ancestors of the specified class enter the bound. -/
theorem grouped {F : α→α} {G : α→Prop} (closed : ∀ x,G (F x) → G x)
    (binary : ∀ x,G x → Binary F x)
    (unary : ∀ v,G ((F^[5]) v) → ∃ k<5,Unique F ((F^[k+1]) v))
    (n r : Nat) (y : α) (hy : G y) : Counts F (5*n+r) y (16^n*2^r) := by
  induction n generalizing y with
  | zero => simpa using crude closed binary r y hy
  | succ n ih =>
    have head : Counts F 5 y 16 := discount closed binary 4 y hy
      (fun v e=>unary v (e ▸ hy))
    have q:=compose head (m:=5*n+r) (C:=16^n*2^r)
      (fun z e=>ih z (inherited closed 5 z (e ▸ hy)))
    simpa only [show 5*(n+1)+r=5+(5*n+r) by omega,Nat.pow_succ,
      Nat.mul_assoc,Nat.mul_left_comm 16,Nat.mul_comm 16] using q

end Rule30Submission.Fiber
