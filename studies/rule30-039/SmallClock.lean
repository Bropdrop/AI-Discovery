import ClockOutputs
import ClockLanguage
import EndpointColor
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

namespace Rule30Submission.SmallClock
open ClockMonoid ClockOutputs ClockGraph GraphLock

abbrev Table (Q : Type) := (Q×Q)→Bool × Option (Q×Q)
variable {Q : Type}

private def records (A : Bool → Rel Q) (l : Q → Bool) (v : List Bool) (s : Table Q) : Prop :=
  (∀ p,(s p).1=true ↔ (out A l v p).Nonempty) ∧
  ∀ p q,apart (word (letter A l) v) p q ↔ (s p).1=true ∧ (s q).1=true ∧
    ((s p).2=none ∨ (s q).2=none ∨ (s p).2≠(s q).2)

private theorem encode (A : Bool → Rel Q) (l : Q → Bool) (v : List Bool) : ∃ s,records A l v s := by
  obtain ⟨reach,color,h,g⟩:=EndpointColor.encode (out A l v)
  exact ⟨fun p=>(reach p,color p),h,fun p q=>(apart_iff A l v p q).trans (g p q)⟩

private theorem shares (A : Bool → Rel Q) (l : Q→Bool) (v w : List Bool) {s : Table Q}
    (h : records A l v s) (g : records A l w s) : Equivalent A l v w := by
  refine ⟨?_,fun p q=>(h.2 p q).trans (g.2 p q).symm⟩
  intro p q
  rw [viable_iff,viable_iff,←h.1 p,←h.1 q,←g.1 p,←g.1 q]

private theorem refl_ (A : Bool → Rel Q) (l : Q→Bool) (v : List Bool) : Equivalent A l v v :=
  ⟨fun _ _=>Iff.rfl,fun _ _=>Iff.rfl⟩

private theorem trans_ (A : Bool → Rel Q) (l : Q→Bool) {u v w : List Bool}
    (h : Equivalent A l u v) (g : Equivalent A l v w) : Equivalent A l u w :=
  ⟨fun p q=>(h.1 p q).trans (g.1 p q), fun p q=>(h.2 p q).trans (g.2 p q)⟩

/-- Recognize the word language with a finite table using only
reachability of endpoint pairs and class names of their singleton outputs.
The machine selects representatives of realized tables by classical choice. -/
theorem dfa [Fintype Q] (A : Bool → Rel Q) (l : Q→Bool) :
    ∃ M : DFA Bool (Bool × Table Q), M.accepts=
      {w : List Bool | w≠[] ∧ Lock (Edge A w) (fun s=>l s.2)} := by
  classical
  let f (w : List Bool) := (encode A l w).choose
  have ok (w : List Bool) : records A l w (f w) := (encode A l w).choose_spec
  let rep (s : Table Q) := if e : ∃w,f w=s then e.choose else []
  have equiv (s : Table Q) (w : List Bool) (h : f w=s) : Equivalent A l (rep s) w := by
    have e : ∃ z,f z=s := ⟨w,h⟩
    simp only [rep,dite_eq_left e]
    exact shares A l _ _ (by simpa only [e.choose_spec] using ok e.choose) (by simpa only [h] using ok w)
  let M : DFA Bool (Bool × Table Q) := {
    start:=(false,f [])
    step:=fun s a=>(true,f (rep s.2++[a]))
    accept:={s | s.1=true ∧ ¬fork (word (letter A l) (rep s.2))} }
  have inv (w : List Bool) : (M.eval w).1=(!w.isEmpty) ∧ Equivalent A l (rep (M.eval w).2) w := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨rfl,equiv _ _ rfl⟩
    | append_singleton w c ih =>
      rw [DFA.eval_append_singleton]
      exact ⟨by simp [M],trans_ A l (equiv _ (rep (M.eval w).2++[c]) rfl)
        (congruent A l ih.2 (refl_ A l [c]))⟩
  refine ⟨M,?_⟩
  ext w
  change ((M.eval w).1=true ∧ ¬fork (word (letter A l) (rep (M.eval w).2))) ↔
    w≠[] ∧ Lock (Edge A w) (fun s=>l s.2)
  rw [(inv w).1,same_rejection A l (inv w).2]
  simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff]
  exact ⟨fun h=>⟨h.1,(ClockLanguage.lock_iff A l w h.1).mpr h.2⟩,
    fun h=>⟨h.1,(ClockLanguage.lock_iff A l w h.1).mp h.2⟩⟩

/-- In particular the full |Q|^4 product-relation table is unnecessary. -/
theorem states [Fintype Q] [DecidableEq Q] : Fintype.card (Bool × Table Q)=
    2*(2*((Fintype.card Q)^2+1))^((Fintype.card Q)^2) := by
  simp [Table,pow_two]

end Rule30Submission.SmallClock
