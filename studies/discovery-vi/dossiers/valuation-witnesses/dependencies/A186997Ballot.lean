import A186997Series

/-! Coefficients of integral powers of the Catalan series, from its defining quadratic. -/
namespace GovernedDiscovery.A186997.Signed
open PowerSeries

private theorem ballot_step (m j : ℕ) :
    coeff (j+1) (H^(m+1)) = coeff (j+1) (H^m) + coeff j (H^(m+2)) := by
  have id : H^(m+1) = H^m + X*H^(m+2) := by
    calc
      H^(m+1) = H^m*(1+X*H^2) := congrArg (H^m*·) H_eq
      _ = _ := by rw [pow_add]; ring
  rw [id,map_add,coeff_succ_X_mul]

/-- Reflected binomial form of the ballot coefficient at positive degree. -/
theorem catalan_power_difference (j m : ℕ) :
    coeff (j+1) (H^m) =
      (((2*j+1+m).choose (j+1):ℕ):ℤ) - (((2*j+1+m).choose j:ℕ):ℤ) := by
  induction j generalizing m with
  | zero =>
    simp [H_pow_coeff_one]
  | succ j ih =>
    induction m with
    | zero =>
      have sym := Nat.choose_symm (n:=2*(j+1)+1) (k:=j+1) (by omega)
      rw [show 2*(j+1)+1-(j+1)=j+1+1 by omega] at sym
      simp [sym]
    | succ m inner =>
      rw [ballot_step,inner,ih]
      let n := 2*(j+1)+1+m
      have a : 2*j+1+(m+2)=n := by dsimp [n]; omega
      have b : 2*(j+1)+1+(m+1)=n+1 := by dsimp [n]; omega
      rw [a,b,Nat.choose_succ_succ',Nat.choose_succ_succ']
      change _ = ↑(n.choose (j+1) + n.choose (j+1+1)) - (↑(n.choose j+n.choose (j+1)):ℤ)
      push_cast
      ring

/-- A division-free coefficient identity valid also at exponent and degree zero. -/
theorem catalan_power_ballot (m j : ℕ) :
    ((2*j+m:ℕ):ℤ) * coeff j (H^m) = (m:ℤ) * ((2*j+m).choose j:ℕ) := by
  cases j with
  | zero => simp [H_pow_coeff_zero]
  | succ j =>
    let n:=2*j+1+m
    have eq : 2*(j+1)+m=n+1 := by dsimp [n];omega
    rw [catalan_power_difference,eq]
    change (↑(n+1:ℕ):ℤ)*(↑(n.choose (j+1))-↑(n.choose j))=
      (m:ℤ)*↑((n+1).choose (j+1))
    have b := congrArg (fun z : ℕ => (z:ℤ)) (Nat.choose_succ_right_eq n j)
    rw [show n-j=j+1+m by dsimp [n];omega] at b
    rw [Nat.choose_succ_succ']
    push_cast at b ⊢
    dsimp [n] at b ⊢
    linear_combination 2*b

/-- The marked version removes the division by the full binomial upper argument. -/
theorem catalan_power_marked (m j : ℕ) :
    ((j:ℤ)+1) * coeff (j+1) (H^m) = (m:ℤ) * ((2*j+m+1).choose j:ℕ) := by
  rw [catalan_power_difference,show 2*j+m+1=2*j+1+m by omega]
  let n:=2*j+1+m
  have b := congrArg (fun z : ℕ => (z:ℤ)) (Nat.choose_succ_right_eq n j)
  rw [show n-j=j+1+m by dsimp [n];omega] at b
  push_cast at b
  dsimp [n] at b
  linear_combination b

#print axioms catalan_power_marked
#print axioms catalan_power_difference
#print axioms catalan_power_ballot
end GovernedDiscovery.A186997.Signed
