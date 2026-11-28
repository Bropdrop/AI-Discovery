import PicardPrecision

/-! Exact leading errors for Picard iteration over normalized formal series. -/

namespace GovernedDiscovery.Picard

open PowerSeries

variable {R : Type*} [CommRing R]

private noncomputable def slope (d : ℕ) (u v : PowerSeries R) : PowerSeries R :=
  ∑ i ∈ Finset.range d, u^i*v^(d-1-i)

private theorem step_difference (d : ℕ) (offset u v : PowerSeries R) :
    step d offset X u - step d offset X v = X * slope d u v * (u-v) := by
  rw [step,step,add_sub_add_left_eq_sub,← mul_sub, ← geom_sum₂_mul u v d]
  exact (mul_assoc ..).symm

private theorem constant_slope (d : ℕ) (u v : PowerSeries R)
    (hu : constantCoeff u=1) (hv : constantCoeff v=1) :
    constantCoeff (slope d u v) = (d : R) := by simp [slope,hu,hv]

/-- If an initial error begins at degree h≥1 with coefficient z, its t-th
Picard error has leading term z*d^t at degree h+t. The factorization remains
valid when that coefficient vanishes in the ground ring. -/
theorem leading_factor (d h t : ℕ) (hh : 0<h) (offset A B W : PowerSeries R)
    (fixed : step d offset X A=A) (normalized : constantCoeff A=1)
    (seed : B-A=X^h*W) :
    ∃ V : PowerSeries R, iterate d offset X B t-A=X^(h+t)*V ∧
      constantCoeff V = constantCoeff W * (d:R)^t := by
  induction t with
  | zero => exact ⟨W,by simpa [iterate] using seed,by simp⟩
  | succ t ih =>
    obtain ⟨V, err, hv⟩ := ih
    let U := iterate d offset X B t
    have hu : constantCoeff U=1 := by
      have m := congrArg (constantCoeff (R:=R)) err
      simpa only [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow (by omega : h+t≠0),
        zero_mul, normalized, sub_eq_zero] using m
    refine ⟨slope d U A*V, ?_, ?_⟩
    · change step d offset X U-A=_
      calc
        _ = step d offset X U-step d offset X A := by rw [fixed]
        _ = X*slope d U A*(U-A) := step_difference .. 
        _ = _ := by
          change U-A=X^(h+t)*V at err
          rw [err, Nat.add_succ, pow_succ]
          ring
    · rw [map_mul, constant_slope _ _ _ hu normalized, hv, pow_succ]
      ring

/-- A monomial perturbation of any normalized fixed point realizes the
precision bound in its first available degree. -/
theorem sharp_coefficient (d h t : ℕ) (hh : 0<h) (offset A : PowerSeries R) (z : R)
    (fixed : step d offset X A=A) (normalized : constantCoeff A=1) :
    coeff (h+t) (iterate d offset X (A+X^h*C z) t-A) = z*(d:R)^t := by
  obtain ⟨V, hv, hc⟩ := leading_factor d h t hh offset A (A+X^h*C z) (C z) fixed normalized
    (by abel)
  rw [hv, coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, hc, constantCoeff_C]

/-- At arity p^r the leading witness is exactly p^(k+r*t), for any choice of
normalized target A. Hence even one extra digit fails uniformly in Z[[X]]. -/
theorem sharp_primePower_coefficient (p r k h t : ℕ) (hh : 0<h) (offset A : PowerSeries ℤ)
    (fixed : step (p^r) offset X A=A) (normalized : constantCoeff A=1) :
    coeff (h+t) (iterate (p^r) offset X (A+X^h*C ((p:ℤ)^k)) t-A) = (p:ℤ)^(k+r*t) := by
  rw [sharp_coefficient _ _ _ hh _ _ _ fixed normalized, Nat.cast_pow, pow_add, pow_mul]

/-- Even the specified 0/1 repunit seed cannot uniformly gain more digits.
A single normalized correction realizes the indicated leading error for every
iteration count simultaneously, with the first discrepancy initially at h. -/
theorem repunit_seed_optimal {p : ℕ} [Fact p.Prime] (r h : ℕ) (hh : 0<h) :
    ∃ A E : PowerSeries ℤ, A = 1 + X*A^(p^r)+p • E ∧ constantCoeff A=1 ∧
      ∀ t, coeff (h+t) (iterate (p^r) (1+p • E) X (GeneralizedParity.repunitLift (p^r)) t-A)
        = (p:ℤ)^(1+r*t) := by
  classical
  let S := GeneralizedParity.repunitLift (p^r)
  let A : PowerSeries ℤ := S-X^h*C (p:ℤ)
  have red : GeneralizedParity.reduceSeries p A = GeneralizedParity.reduceSeries p S := by
    apply (GeneralizedParity.integral_correction_iff p A S).1
    refine ⟨-X^h, ?_⟩
    simp only [A,nsmul_eq_mul,map_natCast]
    ring
  have values (n : ℕ) : ((∃ k, n=GeneralizedParity.repunitIndex (p^r) k) →
      ((coeff n A : ℤ) : ZMod p)=1) ∧ ((¬ ∃ k, n=GeneralizedParity.repunitIndex (p^r) k) →
      ((coeff n A : ℤ) : ZMod p)=0) := by
    have rn := congrArg (coeff n) red
    constructor <;> intro inside <;>
      simpa [S,GeneralizedParity.repunitLift,inside] using rn
  obtain ⟨E,eq⟩ := (GeneralizedParity.integral_primePower_iff_residues p r A).2 values
  have normS : constantCoeff S=1 := by
    have atZero : ∃ k, 0 = GeneralizedParity.repunitIndex (p^r) k := ⟨0,rfl⟩
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [S, GeneralizedParity.repunitLift, atZero]
  have norm : constantCoeff A=1 := by simp [A,hh.ne',normS]
  refine ⟨A,E,eq,norm,?_⟩
  intro t
  have fixed : step (p^r) (1+p • E) X A=A := by
    simpa only [step,add_right_comm] using eq.symm
  have witness := sharp_primePower_coefficient p r 1 h t hh (1+p • E) A fixed norm
  have seed : A + X^h*C ((p:ℤ)^1)=S := by simp [A]
  rwa [seed] at witness

#print axioms repunit_seed_optimal
#print axioms leading_factor
#print axioms sharp_coefficient
#print axioms sharp_primePower_coefficient

end GovernedDiscovery.Picard
