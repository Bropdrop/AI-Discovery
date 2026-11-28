import WeightedRepunit
import BoundedMultiplierGap
import Mathlib.RingTheory.PowerSeries.Expand

/-! A classification for bounded-degree normalized implicit polynomials, obtained
from a forced coefficient gap and the weighted Fuss–Catalan classification. -/
namespace GovernedDiscovery.WeightedRepunit
open PowerSeries GeneralizedParity PolynomialRigidity

private theorem expanded_fixed {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    {t : R} {B : PowerSeries R} (hB : B=1+C t*X*B^d) :
    X*expand d hd B = X*(1+C t*(X*expand d hd B)^d) := by
  have h := congrArg (expand d hd) hB
  simp only [map_add,map_one,map_mul,expand_C,expand_X,map_pow] at h
  conv_lhs => rw [h]
  rw [mul_pow,mul_assoc]

private theorem index_cancel {d n : ℕ} (hd : 0 < d) :
    (∃ k, d*n+1=repunitIndex d (k+1)) ↔ ∃ k,n=repunitIndex d k := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,Nat.eq_of_mul_eq_mul_left hd (Nat.succ.inj h)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,rfl⟩

private theorem dilated_support {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (B : PowerSeries R) :
    (∀ n, coeff n (X*expand d hd B)≠0 ↔ ∃ k,n=repunitIndex d (k+1)) ↔
      ∀ n, coeff n B≠0 ↔ ∃ k,n=repunitIndex d k := by
  have pos := Nat.pos_of_ne_zero hd
  constructor
  · intro h n
    simpa only [coeff_succ_X_mul,coeff_expand_mul,index_cancel pos] using h (d*n+1)
  · intro h n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff,repunitIndex]
    | succ n =>
      rw [coeff_succ_X_mul]
      by_cases dv : d∣n
      · obtain ⟨i,rfl⟩ := dv
        rw [coeff_expand_mul,index_cancel pos,h]
      · rw [coeff_expand_of_not_dvd _ _ _ dv]
        constructor
        · exact fun false_eq => (false_eq rfl).elim
        · rintro ⟨k,hk⟩
          exact (dv ⟨_,Nat.succ.inj hk⟩).elim

/-- Entire support classification for every normalized polynomial driver of degree at most d.
The natural weight t may be any representative of the coefficient of degree d. -/
theorem bounded_polynomial_support_iff {m d t : ℕ} (hm : 1<m) (hd : 1<d)
    {S : PowerSeries (ZMod m)} {P : Polynomial (ZMod m)}
    (hS : S = X*P.eval₂ C S) (h0 : P.coeff 0=1) (hdeg : P.natDegree ≤ d)
    (ht : (t : ZMod m)=P.coeff d) :
    (∀ n, coeff n S ≠ 0 ↔ ∃ k,n=repunitIndex d (k+1)) ↔
      P=1+Polynomial.C (t : ZMod m)*Polynomial.X^d ∧
      ∃ p u r : ℕ, p.Prime ∧ m=p*u ∧ ¬p∣t ∧ u∣t^2 ∧ d=p^r := by
  have forced (hs : ∀ n, coeff n S≠0 ↔ ∃ k,n=repunitIndex d (k+1)) :
      P=1+Polynomial.C (t : ZMod m)*Polynomial.X^d := by
    rw [ht,← degree_bounded_iff_gap hS h0 d hd hdeg]
    intro i hi hid
    by_contra nonzero
    obtain ⟨k,h⟩ := (hs i).mp nonzero
    cases k with
    | zero => simp [repunitIndex] at h; omega
    | succ k =>
      change i=d*(d*repunitIndex d k+1)+1 at h
      have low : d ≤ d*(d*repunitIndex d k+1) := Nat.le_mul_of_pos_right d (Nat.succ_pos (d*repunitIndex d k))
      omega
  obtain ⟨B,hB,_⟩ := exists_unique_weighted m d t
  have reduce (shape : P=1+Polynomial.C (t : ZMod m)*Polynomial.X^d) :
      S=X*expand d (by omega) B := by
    have e := expanded_fixed (by omega : d≠0) hB
    have e' : X*expand d (by omega) B = X*P.eval₂ C (X*expand d (by omega) B) := by
      simpa [shape,Polynomial.eval₂_add,Polynomial.eval₂_mul] using e
    exact (rigidity_iff_of_unit hS e' (h0 ▸ isUnit_one)).mpr rfl
  have arith := source_support_iff m d t hm hd B hB
  constructor
  · intro hs
    have shape := forced hs
    rw [reduce shape] at hs
    exact ⟨shape,arith.mp ((dilated_support (by omega) B).mp hs)⟩
  · rintro ⟨shape,crit⟩
    rw [reduce shape]
    exact (dilated_support (by omega) B).mpr (arith.mpr crit)

#print axioms bounded_polynomial_support_iff
end GovernedDiscovery.WeightedRepunit
