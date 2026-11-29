import R037
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Rule30Submission.WordSuffix

abbrev Word (n : Nat) := Fin n → Bool
def last {m k : Nat} (cut : k≤m) (w : Word m) (i : Fin k) :=
  w ⟨m-k+i.val,by omega⟩

/-- Each allowable k-letter suffix has precisely 2^(m−k) possible
prefixes before any further compatibility restrictions are imposed. -/
theorem count {m k : Nat} (cut : k≤m) (A : Finset (Word m)) (S : Finset (Word k))
    (valid : ∀w∈A,last cut w∈S) : A.card≤2^(m-k)*S.card := by
  classical
  let split (w : Word m) : Word (m-k) × Word k := (fun i=>w ⟨i.val,by omega⟩, last cut w)
  have faithful : Function.Injective split := by
    intro u v eq
    funext i
    by_cases early : i.val<m-k
    · exact congrFun (congrArg Prod.fst eq) ⟨i.val,early⟩
    · have hit := congrFun (congrArg Prod.snd eq) ⟨i.val-(m-k),by omega⟩
      have idx : m-k+(i.val-(m-k))=i.val := by omega
      simpa only [split,last,idx] using hit
  have sub : A.image split ⊆ (Finset.univ : Finset (Word (m-k))) ×ˢ S := by
    rintro _ member
    obtain ⟨w,h,rfl⟩:=Finset.mem_image.mp member
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,valid w h⟩
  have bound:=Finset.card_le_card sub
  simpa [Finset.card_image_of_injective _ faithful,Fintype.card_pi] using bound

end Rule30Submission.WordSuffix
