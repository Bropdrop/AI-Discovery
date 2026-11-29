import Mathlib.Data.Set.Insert

namespace Rule30Submission.EndpointColor

variable {E B : Type}

def apart (F : E → Set B) (p q : E) : Prop :=
  ∃ x∈F p, ∃ y∈F q, x≠y

private def Lone (S : Set B) : Prop := ∃ x,S={x}

/-- A collection of endpoint output sets can be stored as a reachability bit
and one representative endpoint per distinct singleton output, with no output
word recorded. An ambiguous reachable endpoint has color none. -/
theorem encode (F : E → Set B) :
    ∃ (reach : E → Bool) (C : E → Option E),
      (∀ p, reach p=true ↔ (F p).Nonempty) ∧
      ∀ p q, apart F p q ↔ reach p=true ∧ reach q=true ∧
        (C p=none ∨ C q=none ∨ C p≠C q) := by
  classical
  let rep (s : Set B) := if h : ∃e,F e=s then some h.choose else none
  let reach (p : E) := decide (F p).Nonempty
  let C (p : E) := if Lone (F p) then rep (F p) else none
  have spec (r : E) : ∃ e, rep (F r)=some e ∧ F e=F r := by
    have h : ∃e,F e=F r := ⟨r,rfl⟩
    exact ⟨h.choose,by simp [rep,h],h.choose_spec⟩
  have defined (r : E) (h : Lone (F r)) : ∃ e,C r=some e ∧ F e=F r := by
    simpa only [C,ite_eq_left h] using spec r
  have eqcolor (p q : E) (h : F p=F q) : C p=C q := by simp only [C,h]
  have present (p : E) : reach p=true ↔ (F p).Nonempty := by simp [reach]
  refine ⟨reach,C,present,fun p q=>?_⟩
  rw [present,present]
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩
    refine ⟨⟨x,hx⟩,⟨y,hy⟩,?_⟩
    by_cases hp : Lone (F p)
    · by_cases hq : Lone (F q)
      · right;right;intro same
        obtain ⟨e,ce,fe⟩:=defined p hp
        obtain ⟨f,cf,ff⟩:=defined q hq
        rw [ce,cf] at same
        have eq : F p=F q := by rw [←fe,←ff,Option.some.inj same]
        obtain ⟨z,ze⟩:=hq
        rw [eq,ze] at hx
        rw [ze] at hy
        exact ne ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
      · exact Or.inr (Or.inl (by simp [C,hq]))
    · exact Or.inl (by simp [C,hp])
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩,colors⟩
    by_contra h
    have same (a b : B) (ha : a∈F p) (hb : b∈F q) : a=b :=
      of_not_not (fun diff=>h ⟨a,ha,b,hb,diff⟩)
    have xy:=same x y hx hy
    have ep : F p={x} := by
      ext a; constructor
      · intro ha;exact Set.mem_singleton_iff.mpr ((same a y ha hy).trans xy.symm)
      · rintro (rfl : a=x);exact hx
    have eq : F q={x} := by
      ext a;constructor
      · intro ha;exact Set.mem_singleton_iff.mpr (same x a hx ha).symm
      · rintro (rfl : a=x);exact xy ▸ hy
    obtain ⟨e,yes,_⟩:=defined p ⟨x,ep⟩
    have both:=eqcolor p q (ep.trans eq.symm)
    rw [←both,yes] at colors
    simp at colors

end Rule30Submission.EndpointColor
