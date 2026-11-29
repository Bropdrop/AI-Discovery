import PairTree

namespace Rule30Submission.PairCount
open Rule30Submission.ReservoirCount PairTree

private def zeroWord (k : Nat) : Word k := fun _ => false
private def first (P : Nat) := shorten (by omega : 2*P≤4*P)
private def last (P : Nat) (w : Word (4*P)) : Word (2*P) :=
  fun i=>w ⟨2*P+i.val,by omega⟩
private def pack (P : Nat) (a b : Word (2*P)) : Word (4*P) :=
  fun i=>if h : i.val<2*P then a ⟨i.val,h⟩ else b ⟨i.val-2*P,by omega⟩

private theorem first_pack (P : Nat) (a b : Word (2*P)) : first P (pack P a b)=a := by
  funext i
  simp [first,shorten,pack,i.isLt]
private theorem last_pack (P : Nat) (a b : Word (2*P)) : last P (pack P a b)=b := by
  funext i
  simp [last,pack]
private theorem recover (P : Nat) (w : Word (4*P)) : pack P (first P w) (last P w)=w := by
  funext i
  by_cases h : i.val<2*P
  · simp [pack,h,first,shorten]
  · simp [pack,h,last,show 2*P+(i.val-2*P)=i.val by omega]

private theorem marked {k : Nat} (a : Word k) :
    RichImage.popMark k k 0 a ↔ a≠zeroWord k := by
  constructor
  · rintro ⟨S,nonempty,members⟩ h
    obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    obtain ⟨lo,hi,hit⟩:=members j hj
    change (if cond : 0<j ∧ j≤k then a ⟨j-1,by omega⟩ else false) = true at hit
    rw [dite_eq_left (And.intro lo hi),h] at hit
    contradiction
  · intro h
    obtain ⟨j,hit⟩ : ∃ j : Fin k, a j=true := by
      by_contra! none
      exact h (funext (fun i=>Bool.eq_false_iff.mpr (none i)))
    refine ⟨{j.val+1},by simp,?_⟩
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    refine ⟨by omega,by omega,?_⟩
    change (if cond : 0<j.val+1 ∧ j.val+1≤k then a ⟨j.val+1-1,by omega⟩ else false)=true
    simpa only [dite_eq_left (by omega : 0<j.val+1 ∧ j.val+1≤k),Nat.add_sub_cancel] using hit

/-- The actual ordered candidates are in bijection with a nonwhite shared
prefix and an ordered pair of unequal suffixes. No reachability condition
is included in the definition of the candidate set. -/
theorem cardinal (P : Nat) : (candidates P).card =
    (2^(2*P)-1) * (2^(2*P)*(2^(2*P)-1)) := by
  classical
  let W := Word (2*P)
  let codes := ((Finset.univ : Finset W).erase (zeroWord (2*P))) ×ˢ (Finset.univ : Finset W).offDiag
  let f (uv : Word (4*P) × Word (4*P)) := (first P uv.1,last P uv.1,last P uv.2)
  have dec {u v : Word (4*P)} (same : first P u=first P v) (same' : last P u=last P v) : u=v :=
    (recover P u).symm.trans ((congrArg₂ (pack P) same same').trans (recover P v))
  have bij : (candidates P).card=codes.card := by
    apply Finset.card_bij (fun uv _=>f uv)
    · rintro ⟨u,v⟩ member
      obtain ⟨ne,same,lit⟩:=(mem_candidates ..).mp member
      have notzero := (marked _).mp ((RichImage.popMark_truncate (by omega) u).mp lit)
      have suffix : last P u≠last P v := fun h=>ne (dec same h)
      exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨notzero,Finset.mem_univ _⟩,
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,suffix⟩⟩
    · rintro ⟨u,v⟩ hu ⟨x,y⟩ hx same
      have left_ : first P u=first P x := congrArg Prod.fst same
      have mid : last P u=last P x := congrArg (fun a:W×W×W=>a.2.1) same
      have right_ : last P v=last P y := congrArg (fun a:W×W×W=>a.2.2) same
      have a := (mem_candidates ..).mp hu
      have b := (mem_candidates ..).mp hx
      exact Prod.ext (dec left_ mid) (dec (a.2.1.symm.trans (left_.trans b.2.1)) right_)
    · rintro ⟨a,b,c⟩ member
      obtain ⟨nz,off⟩:=Finset.mem_product.mp member
      have ne := (Finset.mem_offDiag.mp off).2.2
      refine ⟨(pack P a b,pack P a c),(mem_candidates ..).mpr ⟨?_,?_,?_⟩,?_⟩
      · intro h
        exact ne (by simpa only [last_pack] using congrArg (last P) h)
      · exact (first_pack ..).trans (first_pack ..).symm
      · apply (RichImage.popMark_truncate (by omega) _).mpr
        change RichImage.popMark (2*P) (2*P) 0 (first P (pack P a b))
        rw [first_pack,marked]
        exact (Finset.mem_erase.mp nz).1
      · simp [f,first_pack,last_pack]
  have count : Fintype.card W=2^(2*P) := by simp [W,Word]
  rw [bij,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.offDiag_card,
    Finset.card_univ,count,Nat.mul_sub (2^(2*P)) (2^(2*P)) 1,Nat.mul_one]

end Rule30Submission.PairCount
