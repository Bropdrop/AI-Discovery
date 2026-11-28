import MultivariateCartier
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius denominator congruence over Z/p^(k+1)

The characteristic-p identity is lifted through the exact powers of p over
the integers, then reduced coefficientwise. The final Cartier transition
needs no additional congruence hypothesis, including for arbitrary series.
-/

namespace GovernedDiscovery.MultivariateCartier
open MvPowerSeries
variable {σ : Type*}

private theorem raise_congruence {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (b : ℕ) (hb : 0<b) (A B : R) (h : (p:R)^b ∣ A-B) :
    (p:R)^(b+1) ∣ A^p-B^p := by
  have bound : b+1 ≤ b*p := by
    have h2 := Nat.mul_le_mul_left b hp.two_le
    omega
  have h1 : (p:R)^(b+1) ∣ (A-B)^p := by
    apply dvd_trans (pow_dvd_pow (p:R) bound)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h _
  have h2 : (p:R)^(b+1) ∣ p*(A-B) := by
    rw [pow_succ']
    exact mul_dvd_mul dvd_rfl h
  simpa only [sub_add_cancel] using hp.dvd_add_pow_sub_pow_of_dvd (A-B) B h1 h2

/-- Powering congruent elements by p^k lifts a single factor p to p^(k+1),
in any commutative ring. -/
theorem power_lift {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (A B : R) (h : (p:R) ∣ A-B) (k : ℕ) :
    (p:R)^(k+1) ∣ A^(p^k)-B^(p^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hn := raise_congruence p hp (k+1) (by omega) (A^(p^k)) (B^(p^k)) ih
    rw [← pow_mul, ← pow_mul] at hn
    simpa only [pow_succ p k] using hn

private theorem integral_seed (p : ℕ) (hp : p.Prime) (L : MvPowerSeries σ ℤ) :
    (p : MvPowerSeries σ ℤ) ∣ L^p-expand p hp.ne_zero L := by
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hz : map f (L^p-expand p hp.ne_zero L) = 0 := by
    rw [map_sub,map_pow,map_expand,sub_eq_zero]
    have h := map_frobenius_expand p hp.ne_zero (f := map f L)
    have hf : frobenius (ZMod p) p = RingHom.id _ := Subsingleton.elim _ _
    rw [hf,MvPowerSeries.map_id,RingHom.id_apply] at h
    exact h.symm
  have hd (i : σ →₀ ℕ) : (p:ℤ) ∣ coeff i (L^p-expand p hp.ne_zero L) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [coeff_map,f,Int.coe_castRingHom,map_zero] using congrArg (coeff i) hz
  choose z hz using hd
  let Z : MvPowerSeries σ ℤ := fun i => z i
  use Z
  ext i
  rw [← map_natCast (C : ℤ →+* MvPowerSeries σ ℤ) p,coeff_C_mul]
  exact hz i

/-- The denominator congruence on actual multivariate power series over every
finite prime-power residue ring; the exponent k=0 includes prime fields. -/
theorem frobenius_denominator (p : ℕ) (hp : p.Prime) (k : ℕ)
    (Q : MvPowerSeries σ (ZMod (p^(k+1)))) :
    Q^(p*p^k) = expand p hp.ne_zero (Q^(p^k)) := by
  let m := p^(k+1)
  let _ : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := Int.castRingHom (ZMod m)
  let L : MvPowerSeries σ ℤ := fun i => (coeff i Q).val
  have lift : map f L = Q := by
    ext i
    rw [coeff_map]
    change (((coeff i Q).val : ℤ) : ZMod m) = coeff i Q
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
  have h := power_lift p hp (L^p) (expand p hp.ne_zero L) (integral_seed p hp L) k
  obtain ⟨Z,hZ⟩ := h
  have killed : (p : MvPowerSeries σ (ZMod m))^(k+1)=0 := by
    rw [← Nat.cast_pow,← map_natCast (C : ZMod m →+* MvPowerSeries σ (ZMod m)) (p^(k+1))]
    exact (congrArg C (ZMod.natCast_self m)).trans (map_zero _)
  have e := congrArg (map f) hZ
  simp only [map_sub,map_mul,map_pow,map_natCast,killed,zero_mul,map_expand,lift] at e
  rw [pow_mul,map_pow]
  exact sub_eq_zero.mp e

/-- Generic prime-power Cartier transition in every dimension, applied to
any finite numerator or formal numerator representing the current state. -/
theorem prime_power_transition (p : ℕ) (hp : p.Prime) (k : ℕ) (r : σ →₀ ℕ)
    (hr : ∀ i, r i<p) (Q T A : MvPowerSeries σ (ZMod (p^(k+1))))
    (hA : A * Q^(p^k) = T) :
    sectionAt p r A * Q^(p^k) = sectionAt p r (T*Q^((p-1)*p^k)) :=
  rational_transition p (p^k) hp.ne_zero r hr Q T A hA (frobenius_denominator p hp k Q)

#print axioms power_lift
#print axioms frobenius_denominator
#print axioms prime_power_transition
end GovernedDiscovery.MultivariateCartier
