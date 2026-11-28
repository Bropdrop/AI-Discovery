import PicardPrecision
import Mathlib.RingTheory.PowerSeries.Trunc

/-! A finite polynomial algorithm with coefficient truncation after every step. -/

namespace GovernedDiscovery.Picard

open PowerSeries GeneralizedParity

variable {R : Type*} [CommRing R]

/-- Keep polynomial coefficients of degrees strictly below N. -/
noncomputable def cut (N : ℕ) (P : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range N, Polynomial.monomial i (P.coeff i)

private theorem cut_eq_trunc (N : ℕ) (P : Polynomial R) :
    cut N P = PowerSeries.trunc N (P : PowerSeries R) := by
  ext n
  classical
  simp [cut, Polynomial.coeff_monomial, coeff_trunc,
    Polynomial.coeff_coe, eq_comm]

/-- All arguments and results are polynomials. The retained degrees are 0,…,N−1. -/
noncomputable def finiteIterate (N d : ℕ) (offset seed : Polynomial R) : ℕ → Polynomial R
  | 0 => cut N seed
  | t+1 => cut N (offset + Polynomial.X * (finiteIterate N d offset seed t)^d)

theorem finite_correct (N d t : ℕ) (offset seed : PowerSeries R) :
    finiteIterate N d (trunc N offset) (trunc N seed) t =
      trunc N (iterate d offset X seed t) := by
  induction t with
  | zero => simp [finiteIterate, cut_eq_trunc, iterate]
  | succ t ih =>
    rw [finiteIterate, ih, cut_eq_trunc, iterate, step, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_X, Polynomial.coe_pow, map_add, map_add, trunc_trunc]
    congr 1
    let B := iterate d offset X seed t
    calc
      _ = trunc N (X * (trunc N ((trunc N B : PowerSeries R)^d) : PowerSeries R)) :=
        (trunc_mul_trunc ..).symm
      _ = _ := by rw [trunc_trunc_pow, trunc_mul_trunc]

private theorem map_iterate {S : Type*} [CommRing S] (f : R →+* S)
    (d t : ℕ) (offset x seed : R) :
    f (iterate d offset x seed t) = iterate d (f offset) (f x) (f seed) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate, step, map_add, map_mul, map_pow, ih]

/-- For K≤1+r*t the finite algorithm computes any requested number of
coefficients modulo p^K from truncated reductions of the offset and repunit seed. -/
theorem finite_residues {p : ℕ} [Fact p.Prime] (r t K N : ℕ) (precision : K ≤ 1+r*t)
    (A E : PowerSeries ℤ) (eq : A = 1 + X*A^(p^r)+p • E) :
    finiteIterate N (p^r) (trunc N (reduceSeries (p^K) (1 + p • E)))
      (trunc N (reduceSeries (p^K) (repunitLift (p^r)))) t =
        trunc N (reduceSeries (p^K) A) := by
  let B := iterate (p^r) (1+p • E) X (repunitLift (p^r)) t
  have err : (p:PowerSeries ℤ)^K ∣ B-A :=
    (pow_dvd_pow _ precision).trans ((dvd_mul_right _ _).trans (repunit_picard_precision r t A E eq))
  obtain ⟨Q,hQ⟩ := err
  have same : reduceSeries (p^K) B = reduceSeries (p^K) A := by
    apply (integral_correction_iff _ _ _).1
    refine ⟨Q, ?_⟩
    rw [nsmul_eq_mul,Nat.cast_pow]
    exact sub_eq_iff_eq_add'.1 hQ
  have mapped := map_iterate (reduceSeries (p^K)) (p^r) t (1+p • E) X (repunitLift (p^r))
  have mapX : reduceSeries (p^K) X = X := PowerSeries.map_X _
  rw [mapX] at mapped
  rw [finite_correct, ← mapped]
  exact congrArg (trunc N) same

#print axioms finite_correct
#print axioms finite_residues

end GovernedDiscovery.Picard
