import DigitDesign

/-! The Fibbinary numbers (OEIS A003714) have binary expansions with no adjacent
ones. Here the inputs are all natural numbers and the coefficients indicate membership. -/

namespace GovernedDiscovery.DigitAutomaton.NoAdjacent

open PowerSeries

/-- States 0, 1, 2 mean "previous digit zero", "previous digit one", and
"already saw 11". Digits arrive from least significant to most significant. -/
def go (q : Fin 3) (r : Fin 2) : Fin 3 :=
  if q=2 then 2 else if r=0 then 0 else if q=0 then 1 else 2

def label (q : Fin 3) : Nat := if q=2 then 0 else 1

private theorem consistent : Compatible (by decide : 1<2) go label := by unfold Compatible; decide

def b : Fin 3 → Nat → Nat := eval (by decide : 1<2) go label

private theorem readBranch : Branches go b := eval_branch (by decide) consistent

def avoids : Bool → List (Fin 2) → Bool
  | _, [] => true
  | prev, r::w => if r=0 then avoids false w else if prev then false else avoids true w

private theorem dead_word (w : List (Fin 2)) : run go 2 w=2 := by
  induction w with
  | nil => rfl
  | cons r w ih => exact ih

private theorem label_word (w : List (Fin 2)) :
    label (run go 0 w)=(if avoids false w then 1 else 0) ∧
      label (run go 1 w)=(if avoids true w then 1 else 0) := by
  induction w with
  | nil => decide
  | cons r w ih =>
    change label (run go (go 0 r) w)=_ ∧ label (run go (go 1 r) w)=_
    by_cases h : r=0
    · simpa [go,h,avoids] using And.intro ih.1 ih.1
    · simpa [go,h,avoids,dead_word,label] using ih.2

theorem target_language (w : List (Fin 2)) :
    b 0 (wordValue w) = if avoids false w then 1 else 0 :=
  (eval_word (by decide) consistent 0 w).trans (label_word w).1

private theorem dead (n : Nat) : b 2 n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : n=0
    · subst n; exact eval_zero (by decide) go label 2
    · change eval _ go label 2 n=0
      rw [eval,dif_neg z]
      exact ih (n/2) (Nat.div_lt_self (by omega) (by decide))

theorem scalar_branches (n : Nat) :
    b 0 (2*n)=b 0 n ∧ b 0 (4*n+1)=b 0 n ∧ b 0 (4*n+3)=0 := by
  constructor
  · exact readBranch 0 n 0
  constructor
  · rw [show 4*n+1=2*(2*n)+1 by omega]
    exact (readBranch 0 (2*n) 1).trans (readBranch 1 n 0)
  · rw [show 4*n+3=2*(2*n+1)+1 by omega]
    exact (readBranch 0 (2*n+1) 1).trans ((readBranch 1 n 1).trans (dead n))

/-- The three residuals are actually required in any deterministic system. -/
theorem minimal_three : (kernel 2 (b 0)).ncard=3 := by
  apply Set.ncard_eq_three.mpr
  have h01 : b 0≠b 1 := fun h => by
    have a := congrFun h 1
    have t : b 0 1=1 ∧ b 1 1=0 := by cbv
    omega
  have h02 : b 0≠b 2 := fun h => by
    have a := congrFun h 0
    have t : b 0 0=1 ∧ b 2 0=0 := by cbv
    omega
  have h12 : b 1≠b 2 := fun h => by
    have a := congrFun h 0
    have t : b 1 0=1 ∧ b 2 0=0 := by cbv
    omega
  refine ⟨b 0,b 1,b 2,h01,h02,h12,?_⟩
  ext f
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨w,rfl⟩
    change residual (b 0) w=b 0 ∨ residual (b 0) w=b 1 ∨ residual (b 0) w=b 2
    rw [residual_state (step:=go) (b:=b) readBranch]
    have all : ∀ q : Fin 3, q=0 ∨ q=1 ∨ q=2 := by decide
    rcases all (run go 0 w) with h|h|h <;> simp [h]
  · rintro (rfl|rfl|rfl)
    · exact ⟨[],rfl⟩
    · exact ⟨[1],residual_state (step:=go) (b:=b) readBranch 0 [1]⟩
    · exact ⟨[1,1],residual_state (step:=go) (b:=b) readBranch 0 [1,1]⟩

noncomputable def F (q : Fin 3) : PowerSeries Nat :=
  designedSeries (by decide : 1<2) go label q

private theorem system (q : Fin 3) : F q = ∑ r : Fin 2, X^r.val * dilate 2 (F (go q r)) := by
  apply (digit_series_iff (by decide : 0<2) go F).mpr _ q
  intro q n r
  simpa [F,designedSeries,b] using readBranch q n r

private theorem dilate_zero : dilate 2 (0 : PowerSeries Nat)=0 := by
  ext n; simp [dilate]

private theorem zero_series : F 2=0 := by
  ext n
  simpa [F,designedSeries,b] using dead n

private theorem dilate_twice (S : PowerSeries Nat) : dilate 2 (dilate 2 S)=dilate 4 S := by
  ext n
  simp only [dilate,coeff_mk]
  by_cases hd : 2∣n
  · rw [if_pos hd]
    have divs : n/2/2=n/4 := Nat.div_div_eq_div_mul n 2 2
    rw [divs]
    simp only [show (2∣n/2) ↔ (4∣n) by omega]
  · rw [if_neg hd,if_neg (show ¬4∣n by omega)]

/-- Eliminating the blocked and dead states gives F(x)=F(x²)+xF(x⁴). -/
theorem scalar_series : F 0=dilate 2 (F 0)+X*dilate 4 (F 0) := by
  have evenOnly : F 1=dilate 2 (F 0) := by
    have e:=system 1
    rw [Fin.sum_univ_two] at e
    simpa [go,zero_series,dilate_zero] using e
  have e:=system 0
  rw [Fin.sum_univ_two] at e
  simpa [go,evenOnly,dilate_twice] using e

theorem first_members : ((List.range 24).filter fun n => b 0 n=1) =
    [0,1,2,4,5,8,9,10,16,17,18,20,21] := by cbv

#print axioms target_language
#print axioms minimal_three
#print axioms scalar_branches
#print axioms scalar_series
#print axioms first_members
end GovernedDiscovery.DigitAutomaton.NoAdjacent
