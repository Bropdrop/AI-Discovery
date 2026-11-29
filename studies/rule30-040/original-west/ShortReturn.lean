import Gap
import Inverse

namespace Rule30Submission.ShortReturn
open Ruliology.CellularAutomata Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.Origin Rule30Submission.RootGap Rule30Submission.Inverse

/-- Trace starts 1,1,0,1,0,... . Only the first three genuine center readings
are consulted. Bit zero in each packed word refers to age zero. -/
private def C : Nat := 0x2aaaaaaaaab
private def E : Nat := 0x4b22c8b22ca
private abbrev M (t : Nat) := orCol (root 1 2) 0 t

private theorem drive (i : Nat) (hi : i<43) : C.testBit i=word 1 2 i := by
  have table : ∀ j : Fin 43, C.testBit j.val=word 1 2 j.val := by decide +kernel
  exact table ⟨i,hi⟩

private theorem east_good : eastOK C E 43 0 0=true := by decide +kernel

private theorem observed (t : Nat) (ht : t<43) : M t=(C ||| E).testBit t := by
  unfold M orCol
  rw [Int.zero_add,Nat.testBit_or,exact_trace,←drive t ht,checked_east 1 2 43 C E drive east_good t ht]

/-- Exactly the three needed mask comparisons agree. They already differ at
the fourth sample, even though the prescribed center continues to alternate. -/
theorem three_ticks :
    (∀ s<3, M (1+s)=M (3+s)) ∧ M 4≠M 6 ∧
    ∃ d : Nat, 3≤d ∧ d≤6 ∧ root 1 2 (-(d:Int))=true := by
  have mask (s : Nat) (hs : s<3) : M (1+s)=M (3+s) := by
    rw [observed _ (by omega),observed _ (by omega)]
    have bits : ∀ i : Fin 3, (C ||| E).testBit (1+i.val)=(C ||| E).testBit (3+i.val) := by decide
    exact bits ⟨s,hs⟩
  have next : M 4≠M 6 := by rw [observed _ (by decide),observed _ (by decide)];decide
  have same (s : Nat) : evol (root 1 2) (1+s) 0=evol (root 1 2) (3+s) 0 := by
    rw [exact_trace,exact_trace,show 3+s=1+s+2 by omega,repeats 1 2 _ (by omega)]
  obtain ⟨d,pos,hi,on⟩ := finite_return (root 1 2) 1 3 0 (by decide) (anchor 1 2 (by decide))
    (fun s _ => same s) mask
  have lo : 3≤d := by
    by_contra h
    exact Bool.false_ne_true ((near_white 1 2 d pos (by omega)).symm.trans on)
  exact ⟨mask,next,d,lo,hi,on⟩

/-- Keeping the earlier comparison age at 2, lag two fails at offset 2. Lag
ten agrees for 30 ticks (12 suffice) and fails on the next tick. -/
theorem multiple_return : M 4≠M 6 ∧ (∀ s<30, M (2+s)=M (12+s)) ∧ M 32≠M 42 := by
  refine ⟨three_ticks.2.1,?_,?_⟩
  · intro s hs
    rw [observed _ (by omega),observed _ (by omega)]
    have b : ∀ i : Fin 30, (C ||| E).testBit (2+i.val)=(C ||| E).testBit (12+i.val) := by decide
    exact b ⟨s,hs⟩
  · rw [observed _ (by decide),observed _ (by decide)];decide

/-- Independent five-tick inverse, giving the exact first forbidden site. -/
theorem first_at_four : root 1 2 (-4)=true ∧ ∀ d : Nat, 0<d → d<4 → root 1 2 (-(d:Int))=false := by
  have dr (t : Nat) (h : t<5) := drive t (by omega)
  have cert := checked_root 1 2 5 C E 17 dr (by decide +kernel) (by decide +kernel)
  refine ⟨(cert 4 (by decide)).trans (by decide),?_⟩
  intro d pos small
  rw [cert d (by omega)]
  have v : ∀ n : Fin 4, 0<n.val → (17:Nat).testBit n.val=false := by decide
  exact v ⟨d,small⟩ pos

end Rule30Submission.ShortReturn
