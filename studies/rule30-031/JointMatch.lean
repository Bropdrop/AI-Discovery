import Synthesis
import JointWest

namespace Rule30Submission.JointMatch
open Ruliology.CellularAutomata Rule30Jen

/-- Every selected interval ends at fine age A+2B. Width B occurs once. -/
def combine (f : Nat→Nat→Bool) (B : Nat) (ds : List Nat) (A : Nat) :=
  xor (f B A) ((ds.map (fun D=>f D (A+2*(B-D)))).foldr xor false)

theorem forced (P : Nat) (pPos : 0<P) :
    ∃ K, 0<K ∧ 256∣K ∧ ∀ (B : Nat) (ds : List Nat), 0<B → 3∣B →
      (∀ D∈ds,D<B) → (∀ D∈B::ds,K∣2*D) → ∀ T, (∀ t≥T,cell (t+P) 0=cell t 0) →
      ¬EventuallyPeriodic (combine Synthesis.remainder B ds) ∧
      ∀ (p N : Nat), 0<p → ∃ t≥N,
        combine Synthesis.remainder B ds (t+p)≠combine Synthesis.remainder B ds t := by
  obtain ⟨K,pos,div,matching⟩:=Synthesis.required_match P pPos
  refine ⟨K,pos,div,?_⟩
  intro B ds bPos mult smaller widths T per
  have common (A : Nat) (late : T≤A) :
      combine JointWest.west B ds A=combine Synthesis.remainder B ds A := by
    have same (D : Nat) (mem : D∈B::ds) (a : Nat) (ha : T≤a) :
        JointWest.west D a=Synthesis.remainder D a := matching D (widths D mem) T per a ha
    have e := List.map_congr_left (l:=ds)
      (f:=fun D=>JointWest.west D (A+2*(B-D))) (g:=fun D=>Synthesis.remainder D (A+2*(B-D)))
      (fun D hd=>same D (List.mem_cons_of_mem B hd) _ (by omega))
    unfold combine
    rw [same B List.mem_cons_self A late,e]
  have bad : ¬EventuallyPeriodic (combine Synthesis.remainder B ds) := by
    rintro ⟨S,p,h,rep⟩
    apply JointWest.singleton B bPos mult ds smaller ⟨T,P,pPos,per⟩
    refine ⟨max T S,p,h,?_⟩
    intro t after
    change combine JointWest.west B ds (t+p)=combine JointWest.west B ds t
    rw [common _ (by omega),common _ (by omega),rep t (by omega)]
  refine ⟨bad,?_⟩
  intro p N positive
  by_contra! allAgree
  exact bad ⟨N,p,positive,allAgree⟩

end Rule30Submission.JointMatch
