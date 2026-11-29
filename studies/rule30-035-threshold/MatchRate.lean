import R035

namespace Rule30Submission.MatchRate
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

private def word (N P n j : Nat) (s : Fin (n*P)) := orCol 0 (N+j*P+s.val)

/-- Number of distinct n-period masked words observed at actual ages N+jP. -/
noncomputable def complexity (N P n : Nat) := Nat.card (Set.range (word N P n))

/-- Lower bound for the relative match length in terms of the actual phase
language, with exact transient dependence, expressed without division:
k (N+P*C) ≥ b*n*P, where C is the number of phase words of n periods. -/
theorem rate (N P n : Nat) (pos : 0<P)
    (period : ∀ t,N≤t → cell (t+P) 0=cell t 0) :
    ∃ i j k : Nat,i<j ∧ j≤complexity N P n ∧ n*P≤k ∧ k<N+j*P ∧
      (N+j*P)*(n*P) ≤ k*(N+P*complexity N P n) ∧
      (∀ s<k,orCol 0 (N+i*P+s)=orCol 0 (N+j*P+s)) ∧
      orCol 0 (N+i*P+k)≠orCol 0 (N+j*P+k) := by
  classical
  let C := complexity N P n
  let α := Set.range (word N P n)
  let _ := Fintype.ofFinite α
  let f (i : Fin (C+1)) : α := ⟨word N P n i,⟨i,rfl⟩⟩
  have small : Fintype.card α < Fintype.card (Fin (C+1)) := by
    simp only [Fintype.card_fin]
    change Fintype.card α < Nat.card α+1
    rw [Nat.card_eq_fintype_card]; omega
  obtain ⟨x,y,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
  obtain ⟨i,j,hij,agree⟩ : ∃ i j : Fin (C+1), i<j ∧ word N P n i=word N P n j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨x,y,lt,congrArg Subtype.val same⟩
    · exact ⟨y,x,lt,congrArg Subtype.val same.symm⟩
  let a:=N+i.val*P
  let b:=N+j.val*P
  have late : a<b := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij pos) N
  have clock (q s : Nat) : cell (N+q*P+s) 0=cell (N+s) 0 := by
    rw [show N+q*P+s=N+s+q*P by omega]
    exact periodic_mul (T:=N) (P:=P) (f:=fun t=>cell t 0) period q (N+s) (by omega)
  have diff : ∃ k, k<b ∧ orCol 0 (a+k)≠orCol 0 (b+k) := by
    by_contra! all_
    exact window_jen late (fun s _ => (clock i s).trans (clock j s).symm) all_
  let k:=Nat.find diff
  have born := Nat.find_spec diff
  have depth : n*P≤k := by
    by_contra! early
    exact born.2 (congrFun agree ⟨k,early⟩)
  have limit : j.val≤C := Nat.le_of_lt_succ j.isLt
  have upper : b≤N+P*C := by
    dsimp [b]; rw [Nat.mul_comm P C]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right P limit) N
  refine ⟨i,j,k,hij,limit,depth,born.1,?_,?_,born.2⟩
  · rw [Nat.mul_comm k]
    exact Nat.mul_le_mul upper depth
  · intro s lt
    by_contra sameS
    exact Nat.not_lt_of_ge (Nat.find_min' diff ⟨by omega,sameS⟩) lt

/-- Low phase complexity suffices to force the numerical part of the
accelerated test. This conclusion asserts no ancestral reset chain. -/
theorem meets_threshold (N P n : Nat) (pos : 0<P)
    (period : ∀ t,N≤t → cell (t+P) 0=cell t 0)
    (few : 3*(N+P*complexity N P n)≤5*(n*P)+2) :
    ∃ i j k : Nat,i<j ∧ n*P≤k ∧ k<N+j*P ∧ 3*(N+j*P)≤5*k+2 ∧
      (∀ s<k,orCol 0 (N+i*P+s)=orCol 0 (N+j*P+s)) ∧
      orCol 0 (N+i*P+k)≠orCol 0 (N+j*P+k) := by
  obtain ⟨i,j,k,hij,maxIndex,depth,early,_,past,apart⟩ := rate N P n pos period
  have bound := Nat.mul_le_mul_right P maxIndex
  rw [Nat.mul_comm P] at few
  exact ⟨i,j,k,hij,depth,early,by omega,past,apart⟩


/-- By any start-age deadline N+P*2^h, some true fork has relative depth
at least h/(N+P*2^h). The bound is stated with products to keep all ages
integral. The first split may occur after the start-age deadline. -/
theorem guaranteed_ratio (N P h : Nat) (pos : 0<P)
    (period : ∀ t,N≤t → cell (t+P) 0=cell t 0) :
    ∃ i j k : Nat,i<j ∧ N+j*P≤N+P*2^h ∧ h≤k ∧ k<N+j*P ∧
      (N+j*P)*h≤k*(N+P*2^h) ∧
      (∀ s<k,orCol 0 (N+i*P+s)=orCol 0 (N+j*P+s)) ∧
      orCol 0 (N+i*P+k)≠orCol 0 (N+j*P+k) := by
  classical
  let len (x : Fin h) : Nat := if cell (N+x.val) 0 then 0 else 1
  have white (x : Fin h) (s : Nat) (lt : s<len x) : cell (N+(x.val+s)) 0=false := by
    cases w : cell (N+x.val) 0 <;> simp [len,w] at lt
    simpa [lt] using w
  have cover (s : Nat) (hs : s<h) (w : cell (N+s) 0=false) :
      ∃ x : Fin h, x.val≤s ∧ s<x.val+len x := ⟨⟨s,hs⟩,le_rfl,by simp [len,w]⟩
  obtain ⟨i,j,k,lt,bound,depth,early,past,apart⟩ :=
    ForkAge.bounded_fork N P h h pos period Fin.val len white cover
  have cap : ∏ x, (len x+1) ≤ 2^h := by
    calc
      _ ≤ ∏ _x : Fin h, (2 : Nat) := by
        gcongr with x
        cases w : cell (N+x.val) 0 <;> simp [len,w]
      _ = _ := by simp
  have start : N+j*P≤N+P*2^h := by
    rw [Nat.mul_comm P]; exact Nat.add_le_add_left (Nat.mul_le_mul_right P (bound.trans cap)) N
  refine ⟨i,j,k,lt,start,depth,early,?_,past,apart⟩
  rw [Nat.mul_comm k]; exact Nat.mul_le_mul start depth

end Rule30Submission.MatchRate
