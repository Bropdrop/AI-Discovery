import ReservoirCount

namespace Rule30Submission.Quantitative

/-- A disjoint triple is one of eight symbols. Off the avoidance family,
    a given suffix can accept at most one first bit. Any leftover bits may
    be fixed in the admissibility predicate. -/
theorem block_count (k : Nat) (special : Fin 8) (ok : Bool → (Fin k→Fin 8) → Prop)
    [DecidableRel ok] (unique : ∀ w,(∃ i,w i=special) → ¬(ok false w ∧ ok true w)) :
    (Finset.univ.filter (fun x : Bool × (Fin k→Fin 8)=>ok x.1 x.2)).card≤8^k+7^k := by
  classical
  let Word:=Fin k→Fin 8
  let slice (b : Bool) := Finset.univ.filter (ok b)
  let allowed := Finset.univ.filter (fun x : Bool × Word=>ok x.1 x.2)
  let parts : ↥allowed ≃ (Σ b : Bool,↥(slice b)) := {
    toFun := fun x=>⟨x.val.1,⟨x.val.2,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.property).2⟩⟩⟩
    invFun := fun x=>⟨(x.1,x.2.val),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.2.property).2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  have total := Fintype.card_congr parts
  simp only [Fintype.card_coe,Fintype.card_sigma,Fintype.sum_bool] at total
  let both:=slice false ∩ slice true
  have avoids (w : ↥both) (i : Fin k) : w.val i≠special := by
    intro hit
    obtain ⟨f,t⟩:=Finset.mem_inter.mp w.property
    exact unique w.val ⟨i,hit⟩ ⟨(Finset.mem_filter.mp f).2,(Finset.mem_filter.mp t).2⟩
  let Other:={j : Fin 8 // j≠special}
  let f (w : ↥both) (i : Fin k) : Other := ⟨w.val i,avoids w i⟩
  have inj : Function.Injective f := by
    intro w v eq
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun eq i)
  have seven : Fintype.card Other=7 := by
    change Fintype.card {j : Fin 8 // ¬j=special}=7
    rw [Fintype.card_subtype_compl]; simp
  have bound : both.card≤7^k := by
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,seven] using
      Fintype.card_le_of_injective f inj
  have all_ : (slice false ∪ slice true).card≤8^k := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using Finset.card_le_univ (slice false ∪ slice true)
  have split := Finset.card_union_add_card_inter (slice false) (slice true)
  change allowed.card≤8^k+7^k
  dsimp only [both] at bound
  omega

/-- Count all choices of the leftover bits together, allowing the
    admissibility test to depend on their complete word. -/
theorem with_remainder (k r : Nat) (special : Fin 8)
    (ok : (Fin r→Bool) → Bool → (Fin k→Fin 8) → Prop) [∀ z,DecidableRel (ok z)]
    (unique : ∀ z w,(∃ i,w i=special) → ¬(ok z false w ∧ ok z true w)) :
    (Finset.univ.filter
      (fun x : (Fin r→Bool) × (Bool × (Fin k→Fin 8))=>ok x.1 x.2.1 x.2.2)).card
      ≤2^r*(8^k+7^k) := by
  classical
  let Tail:=Fin r→Bool
  let Core:=Bool × (Fin k→Fin 8)
  let slice (z : Tail) := Finset.univ.filter (fun v : Core=>ok z v.1 v.2)
  let allowed:=Finset.univ.filter (fun x : Tail × Core=>ok x.1 x.2.1 x.2.2)
  let parts : ↥allowed ≃ (Σ z : Tail,↥(slice z)) := {
    toFun := fun x=>⟨x.val.1,⟨x.val.2,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.property).2⟩⟩⟩
    invFun := fun x=>⟨(x.1,x.2.val),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.2.property).2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  have eq:=Fintype.card_congr parts
  simp only [Fintype.card_coe,Fintype.card_sigma] at eq
  change allowed.card≤_
  rw [eq]
  calc
    ∑ z : Tail,(slice z).card ≤ ∑ _z : Tail,(8^k+7^k) :=
      Finset.sum_le_sum (fun z _=>block_count k special (ok z) (unique z))
    _ = 2^r*(8^k+7^k) := by simp [Tail]

end Rule30Submission.Quantitative
