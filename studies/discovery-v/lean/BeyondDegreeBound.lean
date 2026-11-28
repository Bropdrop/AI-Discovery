import WeightedSubstitution
import PointedPolynomialExistence
import Mathlib.Algebra.Ring.GeomSum

/-! A composite residue-ring counterexample beyond the degree bound for
classification of repunit support. All zero tests in the finite residue
rings are checked by kernel computation. -/

namespace GovernedDiscovery.BeyondDegreeBound
open PowerSeries GeneralizedParity
open GovernedDiscovery.PolynomialRigidity
noncomputable def driver : Polynomial (ZMod 12) :=
  1+Polynomial.C 8*Polynomial.X^3+Polynomial.C 6*Polynomial.X^12

private abbrev red3 := ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)
private abbrev red4 := ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)

private theorem jointly_injective_at_zero (z : ZMod 12) :
    red3 z = 0 ∧ red4 z = 0 ↔ z = 0 := by
  revert z
  decide

private theorem source_forms {S : PowerSeries (ZMod 12)} (hS : S = X*driver.eval₂ C S) :
    (map red3 S = X * (1 + C 2*(map red3 S)^3)) ∧
    (map red4 S = X * (1 + C 2*(map red4 S)^12)) := by
  simp only [driver, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at hS
  constructor
  · have h8 : (8 : PowerSeries (ZMod 3)) = 2 := by
      simpa only [map_ofNat] using congrArg (C : ZMod 3 →+* PowerSeries (ZMod 3)) (by decide : (8:ZMod 3)=2)
    have h6 : (6 : PowerSeries (ZMod 3)) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 3 →+* PowerSeries (ZMod 3)) (by decide : (6:ZMod 3)=0)
    simpa only [map_mul,map_add,map_pow,map_one,map_X,map_C,map_ofNat,h8,h6,zero_mul,add_zero]
      using congrArg (map red3) hS
  · have h8 : (8 : PowerSeries (ZMod 4)) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 4 →+* PowerSeries (ZMod 4)) (by decide : (8:ZMod 4)=0)
    have h6 : (6 : PowerSeries (ZMod 4)) = 2 := by
      simpa only [map_ofNat] using congrArg (C : ZMod 4 →+* PowerSeries (ZMod 4)) (by decide : (6:ZMod 4)=2)
    simpa only [map_mul,map_add,map_pow,map_one,map_X,map_C,map_ofNat,h8,h6,zero_mul,add_zero]
      using congrArg (map red4) hS

private theorem reduced_three_support (T : PowerSeries (ZMod 3))
    (hT : T = X*(1+C 2*T^3)) (n : ℕ) :
    coeff n T ≠ 0 ↔ ∃ k, n=repunitIndex 3 (k+1) := by
  let Q : Polynomial (ZMod 3) := 1+Polynomial.C 2*Polynomial.X^3
  have eq : T = X*Q.eval₂ C T := by simpa [Q, Polynomial.eval₂_add,Polynomial.eval₂_mul] using hT
  have deg : Q.natDegree ≤ 3 := by
    apply le_trans (Polynomial.natDegree_add_le _ _)
    apply max_le (by simp)
    apply le_trans Polynomial.natDegree_mul_le
    simp
  have hm := GovernedDiscovery.WeightedRepunit.bounded_polynomial_support_iff
    (m:=3) (d:=3) (t:=2) (by decide) (by decide) eq (by simp [Q]) deg
    (by simp [Q,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_one])
  exact (hm.mpr ⟨rfl,3,1,1,by decide,by decide,by decide,by decide,by decide⟩) n

private theorem large_coefficient : driver.coeff 12 = 6 := by
  simp [driver, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,Polynomial.coeff_one]

theorem not_cubic_binomial (t : ZMod 12) :
    driver ≠ 1+Polynomial.C t*Polynomial.X^3 := by
  intro he
  have h := congrArg (fun P : Polynomial (ZMod 12) => P.coeff 12) he
  simp only [large_coefficient, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_one] at h
  exact (by decide : (6 : ZMod 12) ≠ 0) (by simpa using h)

theorem driver_degree : driver.natDegree = 12 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [driver,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_one,if_neg (by omega : ¬i=0),if_neg (by omega : ¬i=3),
      if_neg (by omega : ¬i=12),mul_zero,add_zero]
  · rw [large_coefficient]
    decide

theorem above_degree_bound : 3 < driver.natDegree := by rw [driver_degree]; decide

noncomputable def shortSeries : PowerSeries (ZMod 4) := X + C 2 * X^13

theorem shortSeries_fixed : shortSeries = X * (1 + C 2 * shortSeries^12) := by
  have square : (C (2 : ZMod 4) : PowerSeries (ZMod 4)) * C 2 = 0 := by
    rw [← map_mul]
    exact (congrArg C (by decide : (2 : ZMod 4)*2=0)).trans (map_zero _)
  obtain ⟨W,hW⟩ := sub_dvd_pow_sub_pow shortSeries (X : PowerSeries (ZMod 4)) 12
  have hz : C (2 : ZMod 4) * (shortSeries^12-X^12) = 0 := by
    rw [hW, show shortSeries-X = C 2*X^13 by simp [shortSeries]]
    rw [← mul_assoc, ← mul_assoc, square, zero_mul, zero_mul]
  rw [mul_sub, sub_eq_zero] at hz
  rw [hz, shortSeries]
  ring

theorem shortSeries_support (n : ℕ) :
    coeff n shortSeries ≠ 0 ↔ n=1 ∨ n=13 := by
  rw [shortSeries, map_add, coeff_C_mul, coeff_X, coeff_X_pow]
  by_cases one : n=1
  · subst n; decide
  by_cases thirteen : n=13
  · subst n; decide
  simp [one, thirteen]


private theorem mod_four_unique (T : PowerSeries (ZMod 4))
    (hT : T = X*(1+C 2*T^12)) : T = shortSeries := by
  let Q : Polynomial (ZMod 4) := 1+Polynomial.C 2*Polynomial.X^12
  have fixed (A : PowerSeries (ZMod 4)) (hA : A=X*(1+C 2*A^12)) :
      A=X*Q.eval₂ C A := by
    simpa [Q,Polynomial.eval₂_add,Polynomial.eval₂_mul] using hA
  exact (solution_unique Q (fixed _ hT)).trans (solution_unique Q (fixed _ shortSeries_fixed)).symm

/-- The degree-12 driver has precisely the support of the positive ternary
repunits. Its projection modulo four contributes only at degrees 1 and 13,
both already present in the projection modulo three. -/
theorem source_support (S : PowerSeries (ZMod 12)) (hS : S=X*driver.eval₂ C S) (n : ℕ) :
    coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex 3 (k+1) := by
  obtain ⟨h3,h4⟩ := source_forms hS
  have support3 := reduced_three_support (map red3 S) h3 n
  have support4 : coeff n (map red4 S) ≠ 0 ↔ n=1 ∨ n=13 := by
    rw [mod_four_unique _ h4,shortSeries_support]
  rw [coeff_map] at support3 support4
  constructor
  · intro hn
    by_cases three : red3 (coeff n S) = 0
    · have four : red4 (coeff n S) ≠ 0 := fun z =>
        hn ((jointly_injective_at_zero _).mp ⟨three,z⟩)
      rcases support4.mp four with h | h
      · exact ⟨0,h.trans (by decide)⟩
      · exact ⟨2,h.trans (by decide)⟩
    · exact support3.mp three
  · intro h nz
    exact (support3.mpr h) (by rw [nz,map_zero])

/-- An explicit witness to the failure of the cubic-binomial conclusion when
the degree bound is removed. The implicitly defined solution exists uniquely. -/
theorem beyond_degree_counterexample :
    driver.coeff 0 = 1 ∧ 3 < driver.natDegree ∧
    (∀ t : ZMod 12, driver ≠ 1+Polynomial.C t*Polynomial.X^3) ∧
    (∃! S : PowerSeries (ZMod 12), S = X*driver.eval₂ C S) ∧
    ∀ (S : PowerSeries (ZMod 12)), S=X*driver.eval₂ C S →
      ∀ n : ℕ, coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex 3 (k+1) :=
  ⟨by simp [driver], above_degree_bound, not_cubic_binomial,
    existsUnique_pointed driver, source_support⟩

#print axioms source_support
#print axioms beyond_degree_counterexample
end GovernedDiscovery.BeyondDegreeBound
