import TileLocal

namespace Rule30Submission.TileInterior
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.TileRepeat Rule30Submission.TileLocal

private theorem west_bits (k : Nat) :
    let t := 284+256*k
    D 9 t=true ∧ D 10 t=true ∧ D 11 t=false := by
  have phase (j : Nat) (hj : j≤18) : D j (284+256*k)=D j 284 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 284+256*(k+1)=(284+256*k)+256 by omega,WestPhase.shift j _ hj (by omega),ih]
  dsimp only
  rw [phase 9 (by decide),phase 10 (by decide),phase 11 (by decide)]
  simp only [D,←Rule30Window.row_testBit 284 284 (Nat.le_refl 284)]
  decide +kernel

/-- A western occurrence can be read on three fixed *eastern* diagonals.
    The common eastern period then transports it an arbitrary number of times,
    even after the anchor crosses the center. -/
theorem transported (k m : Nat) :
    let t₀ := 284+256*k
    let j := 2*t₀-10
    let t := t₀+m*2^(j+1)
    eastPattern t ((t:Int)-j) := by
  let t₀ := 284+256*k
  let j := 2*t₀-10
  let t := t₀+m*2^(j+1)
  have large : 284≤t₀ := by dsimp [t₀]; omega
  have depth : j+10=2*t₀ := by dsimp [j]; omega
  have phase (h : Nat) (hh : h≤j+1) : R h t=R h t₀ :=
    (per_mono_le hh (per_R_periodic (j+1))).mul m t₀
  change cell t (((t:Int)-j)-1)=true ∧ cell t ((t:Int)-j)=true ∧ cell t (((t:Int)-j)+1)=false
  rw [show (t:Int)-j-1=(t:Int)-((j+1:Nat):Int) by omega,
      show (t:Int)-j+1=(t:Int)-((j-1:Nat):Int) by omega]
  change R (j+1) t=true ∧ R j t=true ∧ R (j-1) t=false
  rw [phase _ (by omega),phase _ (by omega),phase _ (by omega)]
  have w := west_bits k
  change D 9 t₀=true ∧ D 10 t₀=true ∧ D 11 t₀=false at w
  simp only [R,show (t₀:Int)-((j+1:Nat):Int)=9-(t₀:Int) by omega,
    show (t₀:Int)-(j:Int)=10-(t₀:Int) by omega,
    show (t₀:Int)-((j-1:Nat):Int)=11-(t₀:Int) by omega]
  exact w

/-- For any restarted cone and interior margin, genuine eastern 11 tiles
    recur arbitrarily far to the right at arbitrarily late even ages. -/
theorem deep (A L N : Nat) :
    ∃ t x : Nat, Even t ∧ Even x ∧ N<t ∧ N<x ∧ 0<x ∧ x+L≤t-A ∧
      signature t (x:Int) (-1)=(true,true) := by
  let k := A+L
  let t₀ := 284+256*k
  let j := 2*t₀-10
  let h := (N+j+1)*2^(j+1)
  let t := t₀+2*h
  have big : N+j+1≤h := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have t₀_eq : t₀=284+256*(A+L) := rfl
  have j_eq : j+10=2*t₀ := by dsimp [j]; omega
  have te : t=t₀+2*h := rfl
  have inside : j<t := by omega
  have re := transported k (2*(N+j+1))
  change eastPattern (t₀+(2*(N+j+1))*2^(j+1)) _ at re
  rw [Nat.mul_assoc] at re
  change eastPattern t ((t:Int)-j) at re
  refine ⟨t,t-j,⟨t/2,by omega⟩,⟨(t-j)/2,by omega⟩,by omega,by omega,by omega,by omega,?_⟩
  rw [east_iff,show ((t-j:Nat):Int)=(t:Int)-j by omega]
  exact re

end Rule30Submission.TileInterior
