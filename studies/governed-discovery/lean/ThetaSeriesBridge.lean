import ThetaExistence
import UnscaledProducts
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Rat.Cast.Order

namespace GovernedDiscovery.Theta
open PowerSeries
open GeneralizedParity
abbrev Seq (R : Type) := Nat → R

private theorem range_sum {R : Type} [CommRing R] (f : Nat → R) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem mk_conv {R : Type} [CommRing R] (a b : Seq R) :
    PowerSeries.mk (Unscaled.conv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, Unscaled.conv, range_sum]

theorem mk_unit {R : Type} [CommRing R] :
    PowerSeries.mk (Unscaled.unit (R := R)) = 1 := by
  ext n
  simp [PowerSeries.coeff_one, Unscaled.unit]

theorem mk_shift {R : Type} [CommRing R] (d : Nat) (a : Seq R) :
    PowerSeries.mk (Unscaled.shift d a) = X^d * PowerSeries.mk a := by
  ext n
  simp [PowerSeries.coeff_X_pow_mul', Unscaled.shift]

private theorem mk_add {R : Type} [CommRing R] (a b : Seq R) :
    PowerSeries.mk (fun i => a i+b i) = PowerSeries.mk a+PowerSeries.mk b := by ext; simp
private theorem mk_sub {R : Type} [CommRing R] (a b : Seq R) :
    PowerSeries.mk (fun i => a i-b i) = PowerSeries.mk a-PowerSeries.mk b := by ext; simp
private theorem mk_scalar {R : Type} [CommRing R] (k : R) (a : Seq R) :
    PowerSeries.mk (fun i => k*a i) = C k * PowerSeries.mk a := by ext; simp [coeff_C_mul]

private theorem mk_delta : PowerSeries.mk Products.delta = 1 := by
  rw [← mk_unit]; congr 1; funext n; cases n <;> rfl

theorem mk_reciprocal (F G : Products.Series) (recip : Products.reciprocal F G) :
    PowerSeries.mk F * PowerSeries.mk G = 1 := by
  rw [← mk_conv, ← mk_delta]
  exact congrArg PowerSeries.mk (funext recip)

theorem mk_factor (c : Int) (d : Nat) (v a : Products.Series) :
    PowerSeries.mk (Products.factor c d v a) =
      (1 - (c : PowerSeries ℤ) * X^d * PowerSeries.mk v) * PowerSeries.mk a := by
  have eqn : Products.factor c d v a =
      fun i => a i - c*Unscaled.shift d (Unscaled.conv v a) i := by
    funext i
    simp only [Products.factor, Unscaled.shift]
    split <;> simp [Products.conv, Unscaled.conv]
  rw [eqn, mk_sub, mk_scalar, mk_shift, mk_conv]
  have const : C c = (c : PowerSeries ℤ) := by exact map_intCast C c
  rw [const]
  ring

/-- The normalized cutoff polynomial, before the substitution x= q/4, after
any ring homomorphism of the original integer-series ring. -/
theorem norm_step {A : Type} [CommRing A] (T : PowerSeries ℤ →+* A)
    (F G : Products.Series) (d : Nat) :
    let t := T X
    let q := 4*t
    let u := 2*T (PowerSeries.mk F)
    let v := 2*t*T (PowerSeries.mk G)
    T (PowerSeries.mk (Products.product (d+1) F G)) =
      (1-u*q^(d+1))*(1-q^(d+1))*(1-v*q^d)*T (PowerSeries.mk (Products.product d F G)) := by
  simp only [Products.product, mk_factor, mk_delta, map_mul, map_sub, map_pow,
    map_one, map_ofNat, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  simp only [mul_pow, pow_succ (T X) d, pow_succ (4 : A) d]
  ring

/-- Each positive-degree pair is grouped, including the degree-zero pair. -/
noncomputable def paired {R : Type} [CommRing R] (S : PowerSeries R) : Nat → PowerSeries R
  | 0 => 1-S+X
  | d+1 => (1-X^(d+1))*(1-X^(d+1)*S+X^(2*(d+1)+1))*paired S d

private theorem mk_Xcoeff {R : Type} [CommRing R] :
    PowerSeries.mk (fun n => if n=1 then (1:R) else 0) = X := by ext n; simp [coeff_X]

private theorem mk_euler {R : Type} [CommRing R] (d : Nat) (a : Seq R) :
    PowerSeries.mk (Unscaled.euler d a) = (1-X^d)*PowerSeries.mk a := by
  change PowerSeries.mk (fun i => a i - Unscaled.shift d a i) = _
  rw [mk_sub, mk_shift]; ring

/-- Interpret the parent's actual recursively defined unscaled coefficient products. -/
theorem unscaled_stages {R : Type} [CommRing R] (S : Seq R) (d : Nat) :
    PowerSeries.mk (Unscaled.product (-1:R) S d) = paired (PowerSeries.mk S) d := by
  induction d with
  | zero =>
    have eqn : Unscaled.product (-1:R) S 0 = fun n =>
        Unscaled.unit n - S n + (if n=1 then 1 else 0) := by
      funext n; simp [Unscaled.product, Unscaled.correction, Unscaled.initial, sub_eq_add_neg]
    rw [eqn, mk_add, mk_sub, mk_Xcoeff, mk_unit, paired]
  | succ d ih =>
    let a := Unscaled.product (-1:R) S d
    let b := Unscaled.euler (d+1) a
    have eqn : Unscaled.product (-1:R) S (d+1) = fun n =>
        (b n - Unscaled.shift (d+1) (Unscaled.conv S b) n) +
        Unscaled.shift (2*(d+1)+1) b n := by
      funext n
      change Unscaled.initial (-1:R) S n + (Unscaled.correction (-1:R) S d n -
        Unscaled.shift (d+1) a n + Unscaled.shift (d+1) (fun i => -1 * Unscaled.conv S b i) n +
        Unscaled.shift (2*(d+1)+1) (fun i => (-1)*(-1)*b i) n) = _
      have neg : Unscaled.shift (d+1) (fun i => -(Unscaled.conv S b i)) n =
          -(Unscaled.shift (d+1) (Unscaled.conv S b) n) := by simp [Unscaled.shift]; split <;> simp
      simp only [neg_one_mul, neg_neg, one_mul, neg]
      change _ = (Unscaled.initial (-1:R) S n + Unscaled.correction (-1:R) S d n -
          Unscaled.shift (d+1) a n - Unscaled.shift (d+1) (Unscaled.conv S b) n) +
          Unscaled.shift (2*(d+1)+1) b n
      ring
    rw [eqn, mk_add, mk_sub, mk_shift, mk_shift, mk_conv, paired]
    change PowerSeries.mk b - X^(d+1) * (PowerSeries.mk S * PowerSeries.mk b) +
      X^(2*(d+1)+1)*PowerSeries.mk b = _
    rw [show PowerSeries.mk b = (1-X^(d+1))*paired (PowerSeries.mk S) d by
      exact (mk_euler (d+1) a).trans (congrArg ((1-X^(d+1))*·) ih)]
    ring

noncomputable def transfer : PowerSeries ℤ →+* PowerSeries ℚ :=
  (PowerSeries.rescale (1/4 : ℚ)).comp (PowerSeries.map (Int.castRingHom ℚ))

private theorem transfer_X : 4*transfer X = (X : PowerSeries ℚ) := by
  simp only [transfer, RingHom.comp_apply, PowerSeries.map_X, PowerSeries.rescale_X]
  have four : (4 : PowerSeries ℚ) = C (4:ℚ) := (map_ofNat C 4).symm
  rw [four, ← mul_assoc, ← map_mul]
  norm_num

noncomputable def sourceU : PowerSeries ℚ := 2*transfer (PowerSeries.mk Products.thetaF)
noncomputable def sourceV : PowerSeries ℚ := 2*transfer X*transfer (PowerSeries.mk Products.thetaG)

private theorem uv : sourceU*sourceV = X := by
  have recEq :=  mk_reciprocal Products.thetaF Products.thetaG Products.theta_reciprocal
  have t := congrArg transfer recEq
  rw [map_mul, map_one] at t
  unfold sourceU sourceV
  calc
    _ = 4*transfer X*(transfer (mk Products.thetaF)*transfer (mk Products.thetaG)) := by ring
    _ = X := by rw [t, mul_one, transfer_X]

private theorem initial_norm : transfer (PowerSeries.mk
    (Products.product 0 Products.thetaF Products.thetaG)) = 1-sourceU := by
  change transfer (mk (fun i => Products.delta i - 2*Products.thetaF i)) = _
  rw [mk_sub, mk_scalar, mk_delta, map_sub, map_one, map_mul]
  simp [sourceU, map_ofNat]

/-- The finite unscaled product differs from its equally indexed normalized cutoff
by exactly the last reciprocal factor, of initial degree d+1. -/
theorem paired_norm_stages (d : Nat) : paired (sourceU+sourceV) d =
    (1-sourceV * X^d) *
      transfer (PowerSeries.mk (Products.product d Products.thetaF Products.thetaG)) := by
  induction d with
  | zero => rw [paired, initial_norm, pow_zero, mul_one]; have h := uv; grind
  | succ d ih =>
    rw [paired, norm_step, ← sourceU, ← sourceV, transfer_X, ih]
    have pair : 1-X^(d+1)*(sourceU+sourceV)+X^(2*(d+1)+1) =
        (1-sourceU*X^(d+1))*(1-sourceV*X^(d+1)) := by
      have power : (X : PowerSeries ℚ)^(2*(d+1)+1) = X^(d+1)*X^(d+1)*X := by
        rw [← pow_add, ← pow_succ, show (d+1)+(d+1)+1=2*(d+1)+1 by omega]
      rw [power]
      generalize (X : PowerSeries ℚ)^(d+1) = m
      rw [← uv]
      ring
    rw [pair]
    ring

theorem coeff_transfer (a : Products.Series) (n : Nat) :
    coeff n (transfer (PowerSeries.mk a)) = (1/4:ℚ)^n*(a n:ℚ) := by
  simp [transfer, coeff_rescale]

private theorem V_shift : sourceV = X * (C (2*(1/4:ℚ)) * transfer (mk Products.thetaG)) := by
  unfold sourceV
  have e : transfer X = C (1/4:ℚ)*X := by simp [transfer, rescale_X]
  rw [e, map_mul, map_ofNat]
  ring

/-- The rescaled, ungrouped source solution produces the integral unscaled symmetric series. -/
theorem theta_symmetric : (fun n => coeff n (sourceU+sourceV)) =
    Unscaled.castSeq Unscaled.symmetric := by
  apply Unscaled.rational_unique
  intro n
  let S : Seq ℚ := fun i => coeff i (sourceU+sourceV)
  have mkS : mk S = sourceU+sourceV := by ext i; exact coeff_mk i _
  change Unscaled.product (-1:ℚ) S n n = _
  rw [← coeff_mk n (Unscaled.product _ S n), unscaled_stages, mkS, paired_norm_stages]
  let stage := transfer (mk (Products.product n Products.thetaF Products.thetaG))
  have noTail : coeff n (sourceV*X^n*stage) = 0 := by
    rw [V_shift, show X*(C (2*(1/4:ℚ))*transfer (mk Products.thetaG))*X^n*stage =
      X^(n+1)*(C (2*(1/4:ℚ))*transfer (mk Products.thetaG)*stage) by rw [pow_succ]; ring]
    simp [coeff_X_pow_mul']
  change coeff n ((1-sourceV*X^n)*stage) = _
  rw [sub_mul, one_mul, map_sub, noTail, sub_zero]
  change coeff n (transfer (mk _)) = _
  rw [coeff_transfer, Products.theta_equation]
  cases n <;> simp [Products.delta, Unscaled.unit]

/-- The exact index-dependent equality, prior to proving evenness of the unscaled
integral symmetric coefficient. -/
theorem theta_symmetric_coefficient (n : Nat) :
    2 * (Products.thetaF (n+1)+Products.thetaG n) =
      (4:ℤ)^(n+1) * Unscaled.symmetric (n+1) := by
  have h := congrFun theta_symmetric (n+1)
  change coeff (n+1) (sourceU+sourceV) = (Unscaled.symmetric (n+1) : ℚ) at h
  rw [map_add, V_shift, coeff_succ_X_mul, coeff_C_mul, coeff_transfer] at h
  have separate : sourceU = C (2:ℚ)*transfer (mk Products.thetaF) := by
    rw [map_ofNat]; rfl
  rw [separate, coeff_C_mul, coeff_transfer] at h
  have divpow' : (1/4:ℚ)^n*(4:ℚ)^n=1 := by rw [← mul_pow]; norm_num
  have e : 2*((Products.thetaF (n+1):ℚ)+(Products.thetaG n:ℚ)) =
      (4:ℚ)^(n+1)*(Unscaled.symmetric (n+1):ℚ) := by
    rw [← h]
    rw [pow_succ (4:ℚ), pow_succ (1/4:ℚ)]
    grind
  exact_mod_cast e

#print axioms theta_symmetric
#print axioms theta_symmetric_coefficient
end GovernedDiscovery.Theta
