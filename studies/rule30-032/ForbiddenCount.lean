import PairTree

namespace Rule30Submission.ForbiddenCount
open Rule30Submission.ReservoirCount PairTree

/-- The first three spatial readings in increasing positive-site order. -/
def pattern : Word 3 := fun j => decide (j.val = 1)

/-- Subfamily of the existing ordered candidates whose shared prefix begins 010. -/
noncomputable def subfamily (P : Nat) (large : 2≤P) : Finset (Word (4*P) × Word (4*P)) := by
  classical exact (candidates P).filter fun uv => shorten (by omega : 3≤4*P) uv.1=pattern

private def cut (a b n : Nat) (total : a+b=n) : Word n ≃ Word a × Word b where
  toFun w := (shorten (by omega) w,fun j=>w ⟨a+j.val,by omega⟩)
  invFun v := fun j=>if small : j.val<a then v.1 ⟨j.val,small⟩ else v.2 ⟨j.val-a,by omega⟩
  left_inv w := by
    funext j
    by_cases h : j.val<a
    · simp [h,shorten]
    · simp [h,show a+(j.val-a)=j.val by omega]
  right_inv v := by
    apply Prod.ext
    · funext j; simp [shorten,j.isLt]
    · funext j; simp

private theorem occupied (P : Nat) (large : 2≤P) (u : Word (4*P))
    (starts : shorten (by omega : 3≤4*P) u=pattern) :
    RichImage.popMark (4*P) (2*P) 0 u := by
  refine ⟨{2},by simp,?_⟩
  intro j mem
  obtain rfl := Finset.mem_singleton.mp mem
  refine ⟨by omega,by omega,?_⟩
  change (if h : 0<2 ∧ 2≤4*P then u ⟨2-1,by omega⟩ else false)=true
  rw [dite_eq_left (by omega : 0<2 ∧ 2≤4*P)]
  exact congrFun starts (⟨1,by decide⟩ : Fin 3)

/-- Exact number discarded by the prefix 010 condition alone. Both suffix
orientations are counted and no reachability hypothesis enters this count. -/
theorem cardinal (P : Nat) (large : 2≤P) : (subfamily P large).card =
    2^(2*P-3) * (2^(2*P) * (2^(2*P)-1)) := by
  classical
  let E := cut (2*P) (2*P) (4*P) (by omega)
  let F := cut 3 (2*P-3) (2*P) (by omega)
  let W := Word (2*P)
  let A := Word (2*P-3)
  let codes := (Finset.univ : Finset A) ×ˢ (Finset.univ : Finset W).offDiag
  let encode (uv : Word (4*P) × Word (4*P)) := ((F (E uv.1).1).2,(E uv.1).2,(E uv.2).2)
  let decode (t : A × W × W) := (E.symm (F.symm (pattern,t.1),t.2.1),E.symm (F.symm (pattern,t.1),t.2.2))
  have right (t : A × W × W) : encode (decode t)=t := by simp [decode,encode]
  have left (uv : Word (4*P) × Word (4*P)) (h : uv∈subfamily P large) : decode (encode uv)=uv := by
    obtain ⟨hc,head_⟩ := Finset.mem_filter.mp h
    have hp := (mem_candidates P uv.1 uv.2).mp hc
    have eq : (E uv.1).1=(E uv.2).1 := hp.2.1
    have front : (F (E uv.1).1).1=pattern := head_
    change (E.symm (F.symm (pattern,(F (E uv.1).1).2),(E uv.1).2),
      E.symm (F.symm (pattern,(F (E uv.1).1).2),(E uv.2).2))=uv
    rw [←front]
    simp only [Prod.mk.eta,Equiv.symm_apply_apply]
    rw [eq]
    simp
  have bij : (subfamily P large).card = codes.card := by
    apply Finset.card_bij (fun uv _=>encode uv)
    · intro uv h
      have m := (mem_candidates P uv.1 uv.2).mp (Finset.mem_filter.mp h).1
      have same : (E uv.1).1=(E uv.2).1 := m.2.1
      have off : (E uv.1).2≠(E uv.2).2 := fun s=>m.1 (E.injective (Prod.ext same s))
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _,Finset.mem_univ _,off⟩⟩
    · intro u hu v hv eq
      exact (left u hu).symm.trans ((congrArg decode eq).trans (left v hv))
    · intro t ht
      have off := (Finset.mem_offDiag.mp (Finset.mem_product.mp ht).2).2.2
      have head_ : shorten (by omega : 3≤4*P) (decode t).1=pattern := by
        change (F (E (E.symm (F.symm (pattern,t.1),t.2.1))).1).1=pattern
        simp
      refine ⟨decode t,Finset.mem_filter.mpr ⟨(mem_candidates ..).mpr ⟨?_,?_,occupied P large _ head_⟩,
        head_⟩,right t⟩
      · intro eq
        exact off (by simpa [decode] using congrArg (fun w => (E w).2) eq)
      · change (E (E.symm (F.symm (pattern,t.1),t.2.1))).1 =
          (E (E.symm (F.symm (pattern,t.1),t.2.2))).1
        simp
  have ca : Fintype.card A=2^(2*P-3) := by simp [A,Word]
  have cw : Fintype.card W=2^(2*P) := by simp [W,Word]
  rw [bij,Finset.card_product,Finset.offDiag_card,Finset.card_univ,Finset.card_univ,ca,cw,
    Nat.mul_sub (2^(2*P)) (2^(2*P)) 1,Nat.mul_one]

end Rule30Submission.ForbiddenCount
