import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

/-! Exact coefficients of powers of a weighted Fuss–Catalan series over the integers. -/
namespace GovernedDiscovery.WeightedFuss
open PowerSeries

private theorem initial (d : ℕ) (t : ℤ) (B : PowerSeries ℤ)
    (source : B = 1 + C t * X * B^d) (m : ℕ) :
    coeff 0 (B^m) = 1 := by
  have h := congrArg (constantCoeff (R:=ℤ)) source
  simp only [map_add,map_one,map_mul,constantCoeff_X,mul_zero,zero_mul,add_zero] at h
  simp [coeff_zero_eq_constantCoeff_apply,h]

private theorem step (d : ℕ) (t : ℤ) (B : PowerSeries ℤ)
    (source : B = 1 + C t * X * B^d) (m j : ℕ) :
    coeff (j+1) (B^(m+1)) = coeff (j+1) (B^m) + t*coeff j (B^(m+d)) := by
  have e : B^(m+1)=B^m+C t*(X*B^(m+d)) := by
    calc
      _ = B^m*(1 + C t * X * B^d) := congrArg (B^m*·) source
      _ = _ := by rw [pow_add];ring
  rw [e,map_add,coeff_C_mul,coeff_succ_X_mul]

/-- The degree j+1 coefficient of any nonnegative power, in reflected binomial form.
The arity is D+1. This includes unary recursion, zero weight and negative weights. -/
theorem weight_power_difference (D : ℕ) (t : ℤ) (B : PowerSeries ℤ)
    (source : B = 1 + C t * X * B^(D+1)) (j m : ℕ) :
    coeff (j+1) (B^m) = t^(j+1) *
      ((((D+1)*j+D+m).choose (j+1):ℕ) - (D:ℤ)*(((D+1)*j+D+m).choose j:ℕ)) := by
  induction j generalizing m with
  | zero =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [step _ t B source,ih,initial _ t B source]
      simp
      ring
  | succ j ih =>
    induction m with
    | zero =>
      let N:=(D+1)*(j+1)+D
      have b := Nat.choose_succ_right_eq N (j+1)
      have dif : N-(j+1)=D*(j+1+1) := by
        have e : N=j+1+D*(j+1+1) := by dsimp [N];ring
        omega
      rw [dif,←Nat.mul_assoc] at b
      have c := Nat.eq_of_mul_eq_mul_right (by omega : 0<j+1+1) b
      change coeff (j+1+1) (B^0)=t^(j+1+1)*(↑(N.choose (j+1+1))-(D:ℤ)*↑(N.choose (j+1)))
      rw [c]
      simp [mul_comm]
    | succ m inner =>
      rw [step _ t B source,inner,ih]
      let N:=(D+1)*(j+1)+D+m
      have a : (D+1)*j+D+(m+(D+1))=N := by dsimp [N];ring
      have b : (D+1)*(j+1)+D+(m+1)=N+1 := by dsimp [N];ring
      rw [a,b,Nat.choose_succ_succ',Nat.choose_succ_succ']
      change _=t^(j+1+1)*(↑(N.choose (j+1)+N.choose (j+1+1))-
        (D:ℤ)*↑(N.choose j+N.choose (j+1)))
      push_cast
      dsimp [N]
      ring

/-- A division-free formula for every coefficient of a weighted Fuss–Catalan series.
The hypotheses allow arbitrary integer weights, including zero. -/
theorem weight_closed (d : ℕ) (hd : 2≤d) (t : ℤ) (B : PowerSeries ℤ)
    (source : B=1+C t*X*B^d) (n : ℕ) :
    (((d-1)*n+1:ℕ):ℤ)*coeff n B = t^n*((d*n).choose n:ℕ) := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  cases n with
  | zero =>
    have hz := initial _ t B source 1
    simpa using hz
  | succ j =>
    have diff:=weight_power_difference D t B source j 1
    simp only [pow_one] at diff
    let N:=(D+1)*(j+1)
    rw [show (D+1)*j+D+1=N by dsimp [N];ring] at diff
    have b:=Nat.choose_succ_right_eq N j
    rw [show N-j=D*(j+1)+1 by
      have e : N=j+(D*(j+1)+1) := by dsimp [N];ring
      omega] at b
    have bz:=congrArg (fun x:ℕ => (x:ℤ)) b
    push_cast at bz
    rw [diff,show D.succ-1=D by omega]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    change _=t^(j+1)*↑(N.choose (j+1))
    linear_combination (D:ℤ)*t^(j+1)*bz

#print axioms weight_power_difference
#print axioms weight_closed
end GovernedDiscovery.WeightedFuss
