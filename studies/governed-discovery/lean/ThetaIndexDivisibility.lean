import ThetaSeriesBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

namespace GovernedDiscovery.Theta
open PowerSeries
open GeneralizedParity

/-- The contiguous Euler factors with exponents a through a+k-1. -/
noncomputable def eulerBlock (R : Type) [CommRing R] (a : Nat) : Nat → PowerSeries R
  | 0 => 1
  | k+1 => (1+X^(a+k))*eulerBlock R a k

private theorem block_step (R : Type) [CommRing R] (a k : Nat) : eulerBlock R a (k+1) =
    (1+X^(a+k))*eulerBlock R a k := rfl

private theorem block_head (R : Type) [CommRing R] (a k : Nat) :
    eulerBlock R a (k+1) = (1+X^a)*eulerBlock R (a+1) k := by
  induction k with
  | zero => simp [eulerBlock]
  | succ k ih =>
    rw [eulerBlock, ih, block_step R (a+1) k,
      show a+(k+1)=(a+1)+k by omega]
    ring

/-- Exact finite Euler cancellation, before passing to a coefficientwise limit. -/
theorem paired_zero_block (n : Nat) :
    paired (0 : PowerSeries (ZMod 2)) n = eulerBlock (ZMod 2) (n+1) (n+1) := by
  let : CharP (PowerSeries (ZMod 2)) 2 := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 n, ← map_natCast (C (R := ZMod 2)) n,
      map_eq_zero_iff _ C_injective]⟩
  induction n with
  | zero => simp [paired, eulerBlock]
  | succ n ih =>
    rw [paired, ih, block_head (ZMod 2) (n+1) n]
    rw [CharTwo.sub_eq_add, mul_zero, sub_zero]
    have frob : (1+(X : PowerSeries (ZMod 2))^(n+1))^2 = 1+X^(2*(n+1)) := by
      rw [CharTwo.add_sq, one_pow, ← pow_mul, Nat.mul_comm]
    rw [block_step (ZMod 2) (n+1+1) (n+1), block_step (ZMod 2) (n+1+1) n,
      show n+1+1+(n+1) = 2*(n+1)+1 by omega, show n+1+1+n = 2*(n+1) by omega, ← frob]
    ring

private theorem block_low (R : Type) [CommRing R] (a k n : Nat) (low : n<a) :
    coeff n (eulerBlock R a k) = coeff n 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [eulerBlock, add_mul, one_mul, map_add, ih, coeff_X_pow_mul', if_neg (by omega), add_zero]

private theorem map_paired {R A : Type} [CommRing R] [CommRing A] (f : R →+* A)
    (S : PowerSeries R) (n : Nat) :
    PowerSeries.map f (paired S n) = paired (PowerSeries.map f S) n := by
  induction n with
  | zero => simp [paired]
  | succ n ih => simp [paired, ih]

private theorem zero_solves (n : Nat) :
    Unscaled.auxiliary (-1 : ZMod 2) (fun _ => 0) n = -Unscaled.unit n := by
  change Unscaled.product (-1 : ZMod 2) (fun _ => 0) n n = _
  rw [← coeff_mk n (Unscaled.product _ _ n), unscaled_stages]
  have zero : mk (fun _ => (0:ZMod 2)) = 0 := by ext; simp
  rw [zero, paired_zero_block, block_low _ _ _ _ (by omega), coeff_one, ZMod.neg_eq_self_mod_two]
  rfl

private theorem reduced_solves (n : Nat) :
    Unscaled.auxiliary (-1 : ZMod 2) (fun i => (Unscaled.symmetric i : ZMod 2)) n =
      -Unscaled.unit n := by
  let f := Int.castRingHom (ZMod 2)
  have mapS : PowerSeries.map f (mk Unscaled.symmetric) =
      mk (fun i => (Unscaled.symmetric i : ZMod 2)) := by ext; simp [f]
  change Unscaled.product (-1 : ZMod 2) (fun i => (Unscaled.symmetric i : ZMod 2)) n n = _
  rw [← coeff_mk n (Unscaled.product _ _ n), unscaled_stages, ←mapS, ←map_paired,
    coeff_map, ← unscaled_stages, coeff_mk]
  change f (Unscaled.auxiliary (-1:ℤ) Unscaled.symmetric n) = _
  rw [Unscaled.symmetric_equation, map_neg]
  simp [Unscaled.unit, f]

/-- Every coefficient of the actual integral unscaled symmetric series is even. -/
theorem symmetric_even (n : Nat) : (2:ℤ) ∣ Unscaled.symmetric n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := fun i => (Unscaled.symmetric i : ZMod 2)
    let Z := fun _ : Nat => (0:ZMod 2)
    have lower := Unscaled.correction_below (-1 : ZMod 2) S Z n n ih
    have a := reduced_solves n
    have b := zero_solves n
    change Unscaled.initial (-1) S n + Unscaled.correction (-1) S n n = _ at a
    change Unscaled.initial (-1) Z n + Unscaled.correction (-1) Z n n = _ at b
    rw [lower] at a
    have initial : Unscaled.initial (-1) S n = Unscaled.initial (-1) Z n :=
      add_right_cancel (a.trans b.symm)
    simp [Unscaled.initial, S, Z] at initial
    exact initial

/-- The all-index congruence for the parent’s explicitly constructed normalized coefficients. -/
theorem theta_index_divisibility (n : Nat) :
    (4:ℤ)^(n+1) ∣ Products.thetaF (n+1)+Products.thetaG n := by
  obtain ⟨t,even⟩ := symmetric_even (n+1)
  have bridge := theta_symmetric_coefficient n
  rw [even] at bridge
  refine ⟨t,?_⟩
  rw [show (4:ℤ)^(n+1)*(2*t) = 2*(4^(n+1)*t) by ring] at bridge
  omega

/-- At the second positive index the factor 4² is exact up to the odd multiplier 7. -/
theorem theta_sharp_index_two : Products.thetaF 2 = 119 ∧ Products.thetaG 1 = -7 ∧
    Products.thetaF 2 + Products.thetaG 1 = 7*4^2 ∧
    ¬ (2*4^2 : ℤ) ∣ Products.thetaF 2 + Products.thetaG 1 := by
  decide +kernel

#print axioms theta_sharp_index_two
#print axioms paired_zero_block
#print axioms symmetric_even
#print axioms theta_index_divisibility
end GovernedDiscovery.Theta
