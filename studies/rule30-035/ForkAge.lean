import R034
import Mathlib.Data.Fintype.BigOperators

namespace Rule30Submission.ForkAge
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

private theorem stays (a u v : Nat) (ord : u ≤ v)
    (white : ∀ i, u ≤ i → i < v → cell (a+i) 0=false)
    (on : cell (a+u) 1=true) : cell (a+v) 1=true := by
  induction v, ord using Nat.le_induction with
  | base => exact on
  | succ n un ih =>
    have p := ih (fun i lo hi => white i lo (by omega))
    have w := white n un (by omega)
    change rule (cell (a+n) 0) (cell (a+n) 1) (cell (a+n) 2)=true
    rw [w,p]
    rfl

-- First black right-neighbor position on a run, or the run length when absent.
private def switchAt (a L : Nat) : Fin (L+1) :=
  let test (s : Nat) := s = L ∨ cell (a+s) 1 = true
  have ex : ∃ s, test s := ⟨L,Or.inl rfl⟩
  ⟨Nat.find ex,Nat.lt_succ_of_le (Nat.find_min' ex (Or.inl rfl : test L))⟩

private theorem switched (a L r : Nat) (lt : r<L)
    (white : ∀ s, s<L → cell (a+s) 0=false) :
    cell (a+r) 1=true ↔ (switchAt a L).val ≤ r := by
  let test (s : Nat) := s = L ∨ cell (a+s) 1=true
  have ex : ∃ s, test s := ⟨L,Or.inl rfl⟩
  change _ ↔ Nat.find ex ≤ r
  constructor
  · exact fun on => Nat.find_min' ex (Or.inr on : test r)
  · intro le
    have ht := Nat.find_spec ex
    rcases ht with end_ | on
    · omega
    · exact stays a _ r le (fun i _ hi=>white i (by omega)) on

/-- An age bound on a first masked split after at least h matching ticks, in
one chosen starting phase of the singleton's proposed P-clock. Cover the white
ticks by white runs of lengths L; runs may overlap. The later starting age is
at most N + P * product(L+1), and the split occurs before twice that age. -/
theorem bounded_fork (N P h g : Nat) (pos : 0<P)
    (period : ∀ t, N≤t → cell (t+P) 0=cell t 0)
    (start L : Fin g → Nat)
    (runs : ∀ j s, s<L j → cell (N+(start j+s)) 0=false)
    (cover : ∀ s, s<h → cell (N+s) 0=false →
      ∃ j, start j≤s ∧ s<start j+L j) :
    ∃ i j k : Nat, i<j ∧ j≤∏ x, (L x+1) ∧ h≤k ∧ k<N+j*P ∧
      (∀ s, s<k → orCol 0 (N+i*P+s)=orCol 0 (N+j*P+s)) ∧
      orCol 0 (N+i*P+k)≠orCol 0 (N+j*P+k) := by
  classical
  let age (i : Nat) := N+i*P
  have clock (i s : Nat) : cell (age i+s) 0=cell (N+s) 0 := by
    dsimp [age]
    rw [show N+i*P+s=N+s+i*P by omega]
    exact periodic_mul (T:=N) (P:=P) (f:=fun t=>cell t 0) period i (N+s) (by omega)
  let K := ∏ x, (L x+1)
  let code (i : Fin (K+1)) (x : Fin g) := switchAt (age i.val+start x) (L x)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by simp [Fintype.card_pi,K])
  have make (i j : Fin (K+1)) (lt : i<j) (eq : code i=code j) :
      ∃ k, h≤k ∧ k<age j ∧ (∀ s, s<k → orCol 0 (age i+s)=orCol 0 (age j+s)) ∧
        orCol 0 (age i+k)≠orCol 0 (age j+k) := by
    have prefixEq (s : Nat) (small : s<h) : orCol 0 (age i+s)=orCol 0 (age j+s) := by
      unfold orCol
      rw [clock,clock]
      cases w : cell (N+s) 0 with
      | true => rfl
      | false =>
        obtain ⟨x,lo,hi⟩ := cover s small w
        let r := s-start x
        have ix : start x+r=s := by dsimp [r]; omega
        have cap : r<L x := by omega
        have read (n : Fin (K+1)) :
            cell (age n+s) 1=true ↔ (code n x).val≤r := by
          have hit := switched (age n+start x) (L x) r cap (fun v hv => by
            rw [Nat.add_assoc,clock]; exact runs x v hv)
          rwa [Nat.add_assoc,ix] at hit
        have ci := congrFun eq x
        have iffTests : (code i x).val≤r ↔ (code j x).val≤r := by rw [ci]
        have equiv := (read i).trans (iffTests.trans (read j).symm)
        simpa only [Int.zero_add,Bool.false_or] using Bool.eq_iff_iff.mpr equiv
    have later : age i<age j := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) N
    have diff : ∃ k, k<age j ∧ orCol 0 (age i+k)≠orCol 0 (age j+k) := by
      by_contra! same
      exact window_jen later (fun s _ => (clock i s).trans (clock j s).symm) same
    let k := Nat.find diff
    have split := Nat.find_spec diff
    refine ⟨k,?_,split.1,?_,split.2⟩
    · by_contra! early
      exact split.2 (prefixEq k early)
    · intro s small
      by_contra neS
      exact Nat.not_lt_of_ge (Nat.find_min' diff ⟨by omega,neS⟩) small
  rcases lt_or_gt_of_ne ne with hlt|hlt
  · obtain ⟨k,hk,hage,hpast,hbreak⟩ := make a b hlt eq
    exact ⟨a,b,k,hlt,Nat.le_of_lt_succ b.isLt,hk,hage,hpast,hbreak⟩
  · obtain ⟨k,hk,hage,hpast,hbreak⟩ := make b a hlt eq.symm
    exact ⟨b,a,k,hlt,Nat.le_of_lt_succ a.isLt,hk,hage,hpast,hbreak⟩


/-- For every requested length, a finite fork is guaranteed in a specified
age interval. This coarser bound needs no data about the clock's white runs. -/
theorem by_age (N P h : Nat) (pos : 0<P)
    (period : ∀ t, N≤t → cell (t+P) 0=cell t 0) :
    ∃ i j k : Nat, i<j ∧ h≤k ∧ N+j*P+k<2*(N+2^h*P) ∧
      (∀ s, s<k → orCol 0 (N+i*P+s)=orCol 0 (N+j*P+s)) ∧
      orCol 0 (N+i*P+k)≠orCol 0 (N+j*P+k) := by
  let len (x : Fin h) : Nat := if cell (N+x.val) 0 then 0 else 1
  have white (x : Fin h) (s : Nat) (lt : s<len x) : cell (N+(x.val+s)) 0=false := by
    cases w : cell (N+x.val) 0 <;> simp [len,w] at lt
    simpa [lt] using w
  have cover (s : Nat) (hs : s<h) (w : cell (N+s) 0=false) :
      ∃ x : Fin h, x.val≤s ∧ s<x.val+len x :=
    ⟨⟨s,hs⟩,le_rfl,by simp [len,w]⟩
  obtain ⟨i,j,k,ij,jcap,hk,early,match_,diff⟩ :=
    bounded_fork N P h h pos period Fin.val len white cover
  have bound : ∏ x, (len x+1) ≤ 2^h := by
    calc
      _ ≤ ∏ _x : Fin h, (2 : Nat) := by
        gcongr with x
        cases w : cell (N+x.val) 0 <;> simp [len,w]
      _ = _ := by simp
  have cap := Nat.mul_le_mul_right P (jcap.trans bound)
  exact ⟨i,j,k,ij,hk,by omega,match_,diff⟩

end Rule30Submission.ForkAge
