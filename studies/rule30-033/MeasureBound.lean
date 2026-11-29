import R032
import Mathlib.Analysis.SpecificLimits.Basic

namespace Rule30Submission.MeasureBound
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CounterLift

abbrev Prefix (h : Nat) := Fin h→Bool
abbrev Suffix (A k : Nat) := Fin k→Fin A

noncomputable def count {h k A : Nat} (ok : Prefix h → Suffix A k → Prop) : Nat := by
  classical exact (Finset.univ.filter (fun x : Prefix h × Suffix A k=>ok x.1 x.2)).card

private noncomputable def fiber {h k A : Nat} (ok : Prefix h → Suffix A k → Prop) (w : Suffix A k) :
    Finset (Prefix h) := by classical exact Finset.univ.filter (fun p=>ok p w)

private theorem sum_fiber {h k A : Nat} (ok : Prefix h → Suffix A k → Prop) :
    count ok=∑ w,(fiber ok w).card := by
  classical
  let allowed := Finset.univ.filter (fun x : Prefix h × Suffix A k=>ok x.1 x.2)
  let e : ↥allowed ≃ (Σ w : Suffix A k,↥(fiber ok w)) := {
    toFun := fun x=>⟨x.val.2,⟨x.val.1,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.property).2⟩⟩⟩
    invFun := fun x=>⟨(x.2.val,x.1),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.2.property).2⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  simpa only [count,Fintype.card_coe,Fintype.card_sigma] using Fintype.card_congr e

/-- At least one admissible prefix for each suffix gives the sharp lower
    count independently of any synchronization hypothesis. -/
theorem lower (h k A : Nat) (ok : Prefix h → Suffix A k → Prop)
    (realizable : ∀ w,∃p,ok p w) : A^k≤count ok := by
  classical
  rw [sum_fiber]
  calc
    A^k=∑ _w : Suffix A k,1 := by simp [Suffix]
    _ ≤ _ := Finset.sum_le_sum (fun w _=>by
      obtain ⟨p,hit⟩:=realizable w
      exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩)

/-- For each suffix containing the marker, at most one h-bit prefix survives.
    The proof counts disjoint blocks and allows all prefixes on every suffix
    which misses the marker. -/
theorem upper (h k A : Nat) (marker : Fin A) (ok : Prefix h → Suffix A k → Prop)
    (unique : ∀ w,(∃ i,w i=marker) → ∀ p q,ok p w → ok q w → p=q) :
    count ok≤A^k+(2^h-1)*(A-1)^k := by
  classical
  let avoids := Finset.univ.filter (fun w : Suffix A k=>∀ i,w i≠marker)
  let Other:={j : Fin A // j≠marker}
  have alphabet : Fintype.card Other=A-1 := by
    change Fintype.card {j : Fin A // ¬j=marker}=A-1
    rw [Fintype.card_subtype_compl]; simp
  let e : ↥avoids ≃ (Fin k→Other) := {
    toFun := fun w i=>⟨w.val i,(Finset.mem_filter.mp w.property).2 i⟩
    invFun := fun w=>⟨fun i=>(w i).val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>(w i).property⟩⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  have size : avoids.card=(A-1)^k := by
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,alphabet] using Fintype.card_congr e
  have bound (w : Suffix A k) : (fiber ok w).card≤1+(if w∈avoids then 2^h-1 else 0) := by
    by_cases avoid : w∈avoids
    · have free : (fiber ok w).card≤2^h := by
        simpa only [Prefix,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
          Finset.card_le_univ (fiber ok w)
      simp only [ite_eq_left avoid]
      omega
    · have marked : ∃i,w i=marker := by
        by_contra! none
        exact avoid (Finset.mem_filter.mpr ⟨Finset.mem_univ _,none⟩)
      simp only [ite_eq_right avoid,Nat.add_zero]
      exact Finset.card_le_one.mpr (fun p hp q hq=>unique w marked p q
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
  rw [sum_fiber]
  calc
    _ ≤ ∑ w : Suffix A k,(1+(if w∈avoids then 2^h-1 else 0)) := Finset.sum_le_sum (fun w _=>bound w)
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter]
      simp [Suffix,size,Nat.mul_comm]

/-- Every requested h-tick center history and every finite final suffix
    strictly beyond site h are jointly realizable, even from finite support. -/
theorem realize_suffix_closed (h n : Nat) (center suffix : Nat→Bool) :
    ∃ u : Int→Bool, Bounded u ∧ (∀ t≤h,evol u t 0=center t) ∧
      ∀ j<n,evol u h ((h+j+1:Nat):Int)=suffix j := by
  let g (x : Int) := suffix (x.toNat-(h+1))
  obtain ⟨v,_,end_⟩:=patch g h (h+n+1)
  let z:=conf v center
  let R:=2*h+n+2
  let u (x : Int) := if -(R:Int)≤x ∧ x≤R then z x else false
  have same (x : Int) (lo : -(R:Int)≤x) (hi : x≤R) : u x=z x := ite_eq_left ⟨lo,hi⟩
  refine ⟨u,⟨R,fun _ out=>ite_eq_right (by omega)⟩,?_,?_⟩
  · intro t lt
    have e:=light u z t 0 (fun p a b=>same p (by dsimp [R]; omega) (by dsimp [R]; omega))
    exact e.trans ((realize v center).2 t)
  · intro j lt
    let x:Int:=(h+j+1:Nat)
    have e:=light u v h x (fun p a b=>
      (same p (by dsimp [x,R] at *; omega) (by dsimp [x,R] at *; omega)).trans
      ((realize v center).1 p (by dsimp [x] at *; omega)))
    change evol u h x=suffix j
    rw [e,end_ x (by dsimp [x]; omega) (by dsimp [x]; omega)]
    change suffix (x.toNat-(h+1))=suffix j
    rw [show x.toNat-(h+1)=j by dsimp [x]; omega]

theorem realize_suffix (h n : Nat) (center suffix : Nat→Bool) :
    ∃ u : Int→Bool, Bounded u ∧ (∀ t<h,evol u t 0=center t) ∧
      ∀ j<n,evol u h ((h+j+1:Nat):Int)=suffix j := by
  obtain ⟨u,b,c,s⟩:=realize_suffix_closed h n center suffix
  exact ⟨u,b,fun t lt=>c t lt.le,s⟩

private theorem bernoulli (B k : Nat) : (B+k)*B^k≤B*(B+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (B+(k+1))*B^(k+1)=(B*(B+k+1))*B^k := by ring
      _ ≤ ((B+k)*(B+1))*B^k := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((B+k)*B^k)*(B+1) := by ring
      _ ≤ (B*(B+1)^k)*(B+1) := Nat.mul_le_mul_right _ ih
      _ = B*(B+1)^(k+1) := by ring

/-- A completely integral bound on an arbitrary target fraction 1/Q.
    The inequality holds at every k beyond the stated threshold. -/
theorem small_fraction (Q h A k : Nat) (alphabet : 2≤A) (memory : 2*Q≤2^h)
    (wide : 2*Q*(A-1)≤k) :
    Q*(A^k+(2^h-1)*(A-1)^k)≤2^h*A^k := by
  let B:=A-1
  have succ_ : B+1=A := by dsimp [B]; omega
  have lower_ : B*((2*Q)*B^k)≤ B*A^k := by
    calc
      B*((2*Q)*B^k)=(2*Q*B)*B^k := by ring
      _ ≤ (B+k)*B^k := Nat.mul_le_mul_right _ (by dsimp [B] at *; omega)
      _ ≤ B*A^k := by simpa only [succ_] using bernoulli B k
  have ratio : 2*Q*B^k≤A^k := Nat.le_of_mul_le_mul_left lower_ (by dsimp [B]; omega)
  suffices d : 2*(Q*(A^k+(2^h-1)*B^k))≤2*(2^h*A^k) from
    Nat.le_of_mul_le_mul_left d (by decide : 0<2)
  calc
    2*(Q*(A^k+(2^h-1)*B^k)) = (2*Q)*A^k+(2^h-1)*(2*Q*B^k) := by ring
    _ ≤ 2^h*A^k+(2^h-1)*A^k :=
      Nat.add_le_add (Nat.mul_le_mul_right _ memory) (Nat.mul_le_mul_left _ ratio)
    _ ≤ 2^h*A^k+2^h*A^k := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    _ = 2*(2^h*A^k) := by ring

open _root_.Filter Topology in
/-- The two finite counts squeeze the proportion to exactly 1/2^h. This
    is uniform counting of words, without a probabilistic hypothesis on any
    chosen cellular-automaton trajectory. -/
theorem density (h A : Nat) (alphabet : 2≤A) (C : Nat→Nat)
    (lo : ∀ k,A^k≤C k)
    (hi : ∀ k,C k≤A^k+(2^h-1)*(A-1)^k) :
    Tendsto (fun k=>(C k:ℝ)/((2:ℝ)^h*(A:ℝ)^k)) atTop (𝓝 (1/(2:ℝ)^h)) := by
  let B:ℝ:=(2:ℝ)^h
  let x:ℝ:=A
  let y:ℝ:=(A-1:Nat)
  have bh : 0<B := by dsimp [B]; positivity
  have xh : 0<x := by dsimp [x]; exact_mod_cast (show 0<A by omega)
  have yh : 0≤y := by dsimp [y]; positivity
  have yx : y<x := by dsimp [x,y]; exact_mod_cast (show A-1<A by omega)
  have limit := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg yh xh.le) ((div_lt_one xh).mpr yx)
  have upper_ : Tendsto (fun k=>1/B+(y/x)^k) atTop (𝓝 (1/B)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=1/B)).add limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x:=1/B)) upper_
  · intro k
    change 1/B≤(C k:ℝ)/(B*x^k)
    apply (le_div_iff₀ (mul_pos bh (pow_pos xh k))).mpr
    have l : x^k≤(C k:ℝ) := by dsimp [x]; exact_mod_cast lo k
    simpa only [one_div,←mul_assoc,inv_mul_cancel₀ bh.ne',one_mul] using l
  · intro k
    change (C k:ℝ)/(B*x^k)≤1/B+(y/x)^k
    apply (div_le_iff₀ (mul_pos bh (pow_pos xh k))).mpr
    have hnat := (hi k).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right ((A-1)^k) (Nat.sub_le (2^h) 1)) (A^k))
    have hr : (C k:ℝ)≤x^k+B*y^k := by dsimp [x,y,B]; exact_mod_cast hnat
    calc
      (C k:ℝ)≤x^k+B*y^k := hr
      _ = (1/B+(y/x)^k)*(B*x^k) := by
        rw [div_pow]
        field_simp

end Rule30Submission.MeasureBound
