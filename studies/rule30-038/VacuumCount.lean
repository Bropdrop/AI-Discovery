import Fiber

namespace Rule30Submission.VacuumCount
open Function Rule30Submission.Fiber

variable {α : Type*}

private theorem inherited {F : α→α} {C : α→Prop} (closed : ∀x,C (F x) → C x)
    (n : Nat) (v : α) (hv : C ((F^[n]) v)) : C v := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih => exact closed v (ih (F v) hv)

/-- Adjoin all m-step ancestors of each member of an exact n-step fiber. -/
private theorem collect {F : α→α} {x : α} {n m : Nat} (A : Finset α)
    (exact_ : ∀ z,z∈A ↔ (F^[n]) z=x) (B : α→Nat)
    (pieces : ∀y,y∈A → Counts F m y (B y)) :
    Counts F (n+m) x (∑ y∈A,B y) := by
  classical
  let children (y : α) := if h : y∈A then (pieces y h).choose else ∅
  have spec (y : α) (h : y∈A) : (children y).card≤B y ∧ ∀ z,z∈children y ↔ (F^[m]) z=y := by
    simp only [children,dite_eq_left h]; exact (pieces y h).choose_spec
  refine ⟨A.biUnion children,Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun y h=>(spec y h).1)),?_⟩
  intro z
  rw [Finset.mem_biUnion,Function.iterate_add_apply]
  constructor
  · rintro ⟨y,h,in_⟩; rw [((spec y h).2 z).mp in_]; exact (exact_ y).mp h
  · intro h
    have ok:=(exact_ _).mpr h
    exact ⟨_,ok,((spec _ ok).2 z).mpr rfl⟩

private theorem crude {F : α→α} {C : α→Prop} (closed : ∀x,C (F x) → C x)
    (once : ∀x,C x → Counts F 1 x 3) (n : Nat) (x : α) (hx : C x) :
    Counts F n x (3^n) := by
  classical
  induction n with
  | zero => exact ⟨{x},by simp,by simp⟩
  | succ n ih =>
    obtain ⟨A,card,exact_⟩:=ih
    have all_:=collect A exact_ (fun _=>3) (fun y h=>once y (inherited closed n y (((exact_ y).mp h) ▸ hx)))
    obtain ⟨U,bound,spec⟩:=all_
    exact ⟨U,(by simpa [Nat.pow_succ] using bound.trans (by simpa using Nat.mul_le_mul_right 3 card)),spec⟩

/-- At most two exceptional rows can persist in any ancestor level.
Their excess branching contributes a fixed additive term per block,
even when paths may wait at the vacuum for arbitrarily many steps. -/
theorem vacuum {F : α→α} {G C : α→Prop} (z0 z1 : α)
    (closed : ∀x,C (F x) → C x)
    (except : ∀x,C x → ¬G x → x=z0 ∨ x=z1)
    (once : ∀x,C x → Counts F 1 x 3)
    (good : ∀x,G x → Counts F 5 x 16)
    (n r : Nat) (x : α) (hx : C x) :
    Counts F (5*n+r) x (34*16^n*3^r) := by
  classical
  have level (k : Nat) : ∃ A : Finset α, A.card+33 ≤ 34*16^k ∧
      ∀ z,z∈A ↔ (F^[5*k]) z=x := by
    induction k with
    | zero => exact ⟨{x},by simp,by simp⟩
    | succ k ih =>
      obtain ⟨A,card,exact_⟩:=ih
      have member (y : α) (ok : y∈A) := inherited closed (5*k) y (((exact_ y).mp ok) ▸ hx)
      let budget (y : α):Nat := if G y then 16 else 243
      have total : (∑ y∈A,budget y) ≤ A.card*16+486 := by
        have small : (A.filter (fun y=>¬G y)).card≤2 := by
          apply (Finset.card_le_card (t:={z0,z1}) ?_).trans Finset.card_le_two
          intro y h
          obtain ⟨inside,out⟩:=Finset.mem_filter.mp h
          simpa using except y (member y inside) out
        rw [←Finset.sum_filter_add_sum_filter_not A G]
        calc
          _ = (A.filter G).card*16 + (A.filter (fun y=>¬G y)).card*243 := by
            congr 1
            · calc
                _ = ∑ _y∈A.filter G,16 := Finset.sum_congr rfl fun y h=>ite_eq_left (Finset.mem_filter.mp h).2
                _ = _ := by simp
            · calc
                _ = ∑ _y∈A.filter (fun y=>¬G y),243 := Finset.sum_congr rfl fun y h=>ite_eq_right (Finset.mem_filter.mp h).2
                _ = _ := by simp
          _ ≤ _ := by have := Finset.card_filter_le A G; omega
      have all_:=collect A exact_ budget (m:=5) (fun y inside=>by
        by_cases g:G y
        · simpa [budget,g] using good y g
        · simpa [budget,g] using crude closed once 5 y (member y inside))
      obtain ⟨U,upper,spec⟩:=all_
      have hcalc : U.card+33 ≤ 34*(16^k * 16) := by
        have lim:=upper.trans total
        omega
      refine ⟨U,by simpa only [Nat.pow_succ] using hcalc,?_⟩
      simpa only [Nat.mul_succ] using spec
  obtain ⟨A,card,exact_⟩:=level n
  have all_:=collect A exact_ (fun _=>3^r) (fun y mem=>crude closed once r y
    (inherited closed (5*n) y (((exact_ y).mp mem) ▸ hx)))
  obtain ⟨U,upper,spec⟩:=all_
  refine ⟨U,?_,spec⟩
  simpa using upper.trans (by simpa using Nat.mul_le_mul_right (3^r) (show A.card≤34*16^n by omega))

end Rule30Submission.VacuumCount
