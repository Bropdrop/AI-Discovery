import R034
import Ruliology.CellularAutomata.Rule30WhiteSpacing

namespace Rule30Submission.FiniteFront
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen Rule30Diagonals

/-- Exact finite front. While the center and its effective eastern input
agree, a solid western triangle agrees. A first split of the input at H
forces opposite bits on the entire immediately preceding characteristic. -/
theorem reconstruct {a b H : Nat}
    (center : ∀ s≤H+1, cell (a+s) 0=cell (b+s) 0)
    (past : ∀ s<H, orCol 0 (a+s)=orCol 0 (b+s))
    (fork : orCol 0 (a+H)≠orCol 0 (b+H)) :
    (∀ s k : Nat, s+k≤H → cell (a+s) (-(k:Int))=cell (b+s) (-(k:Int))) ∧
    ∀ s k : Nat, s+k=H → cell (a+s) (-(k:Int)-1)≠cell (b+s) (-(k:Int)-1) := by
  have triangle (s k : Nat) (h : s+k≤H) :
      cell (a+s) (-(k:Int))=cell (b+s) (-(k:Int)) := by
    simpa only [Int.zero_sub] using (determine (i:=0) H (fun r e=>center r (by omega)) past k s h).1
  refine ⟨triangle,?_⟩
  intro s k
  induction k generalizing s with
  | zero =>
    intro e same
    have bse : s=H := by omega
    subst s
    change cell (a+H) (0-1)=cell (b+H) (0-1) at same
    rw [cell_left',cell_left',show a+H+1=a+(H+1) by omega,
      show b+H+1=b+(H+1) by omega,center (H+1) le_rfl] at same
    exact fork (Bool.xor_right_inj.mp same)
  | succ k ih =>
    intro e same
    apply ih (s+1) (by omega)
    have u := cell_left' (a+s) (-(k:Int)-1)
    have v := cell_left' (b+s) (-(k:Int)-1)
    have now := triangle s (k+1) (by omega)
    have eastern := triangle s k (by omega)
    have loc : -((k+1:Nat):Int)= -(k:Int)-1 := by omega
    rw [loc] at same now
    rw [u,v] at same
    unfold orCol at same
    rw [show -(k:Int)-1+1= -(k:Int) by omega,now,eastern] at same
    simpa only [Nat.add_assoc] using Bool.xor_left_inj.mp same

/-- A black bit at later-row western depth j outside the earlier support
shortens the maximal matching window by at least j. No split, periodicity,
or information outside these two finite observed clocks is assumed. -/
theorem boundary {a b H j : Nat} (outside : a+j<b) (black : D j b=true)
    (center : ∀ s≤H, cell (a+s) 0=cell (b+s) 0)
    (past : ∀ s<H, orCol 0 (a+s)=orCol 0 (b+s)) : H+j+1≤b := by
  by_contra! fail
  have same := (determine (i:=0) H center past (b-j) 0 (by omega)).1
  simp only [Nat.add_zero,Int.zero_sub] at same
  have site : -((b-j:Nat):Int)=(j:Int)-b := by omega
  rw [site,cell_eq_false_of_lt a _ (by omega)] at same
  change false=D j b at same
  rw [black] at same
  contradiction

/-- From later base age two onward, even a one-cell lag cannot saturate
the naive western-edge bound. For lag one, depth two is white opposite
the younger row's black depth one. All larger lags expose depth one. -/
theorem strict_edge {a b H : Nat} (ordered : a<b) (age : 2≤b)
    (center : ∀ s≤H, cell (a+s) 0=cell (b+s) 0)
    (past : ∀ s<H, orCol 0 (a+s)=orCol 0 (b+s)) : H+2≤b := by
  by_cases far : a+1<b
  · have black : D 1 b=true := by
      simpa only [show b-1+1=b by omega] using D_one (b-1)
    exact boundary far black center past
  · have step : a+1=b := by omega
    by_contra! near
    have same := (determine (i:=0) H center past (b-2) 0 (by omega)).1
    simp only [Nat.add_zero,Int.zero_sub] at same
    have u : cell a (-((b-2:Nat):Int))=D 1 a := by
      unfold D
      congr 1
      omega
    have v : cell b (-((b-2:Nat):Int))=D 2 b := by
      unfold D
      congr 1
      omega
    have black : D 1 a=true := by
      simpa only [show a-1+1=a by omega] using D_one (a-1)
    rw [u,v,black,Rule30WhiteSpacing.D_two_eq_false b age] at same
    contradiction

/-- Equality in the two-tick bound of strict_edge is attained when the
common observations begin at ages 0 and 3, at horizon 1. -/
theorem strict_edge_attained :
    (∀ s≤1, cell (0+s) 0=cell (3+s) 0) ∧
    (∀ s<1, orCol 0 (0+s)=orCol 0 (3+s)) ∧ 1+2=3 := by
  constructor
  · intro s h
    interval_cases s <;> decide
  · constructor
    · intro s h
      have : s=0 := by omega
      subst s
      decide
    · rfl

/-- Finite, explicit sufficient width and age thresholds. For every m≥1 a
common clock window loses at least 6m−2 ticks relative to the later base
age. The depth and settling bounds come from the official Western-diagonal
spacing and front laws. -/
theorem effective {a b H m : Nat} (pos : 1≤m)
    (gap : a+(2^(2*2^(m-1))+2) ≤ b)
    (mature : 1+(2^(2*2^(m-1))+1)*2^(m+1) ≤ b)
    (center : ∀ s≤H, cell (a+s) 0=cell (b+s) 0)
    (past : ∀ s<H, orCol 0 (a+s)=orCol 0 (b+s)) :
    H+6*m≤b+2 := by
  obtain ⟨w,lo,hi,white,counts⟩ := Rule30WhiteSpacing.exists_first_white_spaced m pos
  have step (i : Nat) : Rule30LeftReset.whiteCount (i+1)≤Rule30LeftReset.whiteCount i+1 := by
    simp only [Rule30LeftReset.whiteCount]
    split <;> omega
  have wc : Rule30LeftReset.whiteCount w ≤ m := by
    have wpos : 0<w := by omega
    have a := counts (w-1) (by omega)
    have c := step (w-1)
    rw [show w-1+1=w by omega] at c
    omega
  have wc' := step w
  have bound := Rule30SettledBarrierEffective.frontBound_le_of_whiteCount_le
    (k:=w+2) (c:=m+1) (fun i h=>by
      by_cases ilt : i<w
      · have := counts i ilt; omega
      · rcases (show i=w ∨ i=w+1 by omega) with rfl|rfl <;> omega)
  obtain ⟨S,blk⟩ := Rule30LeftUnbounded.D_black_after_white white
  have reach := Nat.mul_le_mul_right (2^(m+1)) (show w+2≤2^(2*2^(m-1))+1 by omega)
  have black := Rule30SettledBarrierEffective.black_from_frontBound blk b (by omega)
  have hit := boundary (a:=a) (j:=w+2) (by omega) black center past
  omega

/-- One threshold on the age difference suffices, independently of the earlier
age. This yields an additive deficit of order log(log(b-a)). -/
theorem lag_only {a b H m : Nat} (large : 2≤m)
    (gap : a+2^(2^(m+1)) ≤ b)
    (center : ∀ s≤H, cell (a+s) 0=cell (b+s) 0)
    (past : ∀ s<H, orCol 0 (a+s)=orCol 0 (b+s)) :
    H+6*m≤b+2 := by
  have mstep : 2*2^(m-1)=2^m := by
    rw [Nat.mul_comm,←pow_succ,show m-1+1=m by omega]
  let X := 2^(2^m)
  have square : 2^(2^(m+1))=X*X := by
    dsimp only [X]
    rw [pow_succ 2 m,Nat.mul_two,pow_add]
  have exponent : m+1<2^m := by
    have small := Nat.lt_two_pow_self (n:=m-1)
    omega
  have lt : 2^(m+1)<X := Nat.pow_lt_pow_right (by decide) exponent
  have xlarge : 2≤X := by have:=Nat.two_pow_pos (m+1); omega
  have age : 1+(X+1)*2^(m+1)≤X*X := by
    have bound := Nat.mul_le_mul_left X (show 2^(m+1)+1≤X by omega)
    rw [Nat.mul_add,Nat.mul_one] at bound
    rw [Nat.succ_mul]
    omega
  rw [square] at gap
  apply effective (by omega : 1≤m) (center:=center) (past:=past)
  · rw [mstep]
    change a+(X+2)≤b
    have bound := Nat.mul_le_mul_left X xlarge
    rw [Nat.mul_two] at bound
    omega
  · rw [mstep]
    change 1+(X+1)*2^(m+1)≤b
    omega

/-- With the actual Rule 150 singleton, agreement of center and effective
input (center XOR right) lasts from ages 0 and 256 for 255 ticks. These
ages meet the m=2 thresholds of the Rule 30 bound. -/
theorem additive_control :
    (∀ s, SourceMemory.run (SourceMemory.point 0) s 0 =
      SourceMemory.run (SourceMemory.point 0) (256+s) 0) ∧
    (∀ s<255, xor (SourceMemory.run (SourceMemory.point 0) s 0) (Front150.neighbor s) =
      xor (SourceMemory.run (SourceMemory.point 0) (256+s) 0) (Front150.neighbor (256+s))) ∧
    Front150.neighbor 255 ≠ Front150.neighbor 511 ∧
    0+(2^(2*2^(2-1))+2)≤256 ∧ 1+(2^(2*2^(2-1))+1)*2^(2+1)≤256 ∧
    ¬(255+6*2≤256+2) := by
  obtain ⟨black,diff,match_⟩ := Front150.punctured 8
  change Front150.neighbor 255 ≠ Front150.neighbor 511 at diff
  refine ⟨fun s=>(black s).trans (black (256+s)).symm,?_,diff,by decide,by decide,by decide⟩
  intro s hs
  have eq := (match_ (255-s) (by omega) (by omega)).1
  change Front150.neighbor (255-(255-s))=Front150.neighbor (511-(255-s)) at eq
  rw [show 255-(255-s)=s by omega,show 511-(255-s)=256+s by omega] at eq
  rw [black,black,eq]

end Rule30Submission.FiniteFront
