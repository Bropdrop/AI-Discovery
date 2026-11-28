import WeightedSubstitution
import PointedPolynomialExistence
import Mathlib.Algebra.Ring.GeomSum

/-! An unbounded family of non-binomial drivers with full positive ternary
repunit support over the composite residue ring modulo twelve. -/

namespace GovernedDiscovery.BeyondDegreeFamily
open PowerSeries GeneralizedParity
open GovernedDiscovery.PolynomialRigidity
noncomputable def driver (e : ℕ) : Polynomial (ZMod 12) :=
  1+Polynomial.C 8*Polynomial.X^3+Polynomial.C 6*Polynomial.X^e

private abbrev red3 := ZMod.castHom (by decide : 3 ∣ 12) (ZMod 3)
private abbrev red4 := ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)

private theorem jointly_injective_at_zero (z : ZMod 12) :
    red3 z = 0 ∧ red4 z = 0 ↔ z = 0 := by
  revert z
  decide

private theorem source_forms (e : ℕ) {S : PowerSeries (ZMod 12)} (hS : S = X*(driver e).eval₂ C S) :
    (map red3 S = X * (1 + C 2*(map red3 S)^3)) ∧
    (map red4 S = X * (1 + C 2*(map red4 S)^e)) := by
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


theorem driver_degree (e : ℕ) (he : 3<e) : (driver e).natDegree = e := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [driver,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
      Polynomial.coeff_one,if_neg (by omega : ¬i=0),if_neg (by omega : ¬i=3),
      if_neg (by omega : ¬i=e),mul_zero,add_zero]
  · have hc : (driver e).coeff e = 6 := by
      simp only [driver,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
        Polynomial.coeff_one,if_neg (by omega : ¬e=0),if_neg (by omega : ¬e=3),
        if_true,mul_zero,mul_one,zero_add,add_zero]
    rw [hc]
    decide

theorem not_cubic_binomial (e : ℕ) (he : 3<e) (t : ZMod 12) :
    driver e ≠ 1+Polynomial.C t*Polynomial.X^3 := by
  intro bad
  let _ : Nontrivial (ZMod 12) := ⟨⟨0,1,by decide⟩⟩
  have hd : (1+Polynomial.C t*Polynomial.X^3).natDegree ≤ 3 := by
    apply le_trans (Polynomial.natDegree_add_le _ _)
    apply max_le (by simp)
    apply le_trans Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add, le_refl]
  rw [← bad,driver_degree e he] at hd
  omega

noncomputable def shortSeries (e : ℕ) : PowerSeries (ZMod 4) := X + C 2 * X^(e+1)

theorem shortSeries_fixed (e : ℕ) :
    shortSeries e = X * (1 + C 2 * (shortSeries e)^e) := by
  have square : (C (2 : ZMod 4) : PowerSeries (ZMod 4)) * C 2 = 0 := by
    rw [← map_mul]
    exact (congrArg C (by decide : (2 : ZMod 4)*2=0)).trans (map_zero _)
  obtain ⟨W,hW⟩ := sub_dvd_pow_sub_pow (shortSeries e) (X : PowerSeries (ZMod 4)) e
  have hz : C (2 : ZMod 4) * ((shortSeries e)^e-X^e) = 0 := by
    rw [hW, show shortSeries e-X = C 2*X^(e+1) by simp [shortSeries]]
    rw [← mul_assoc, ← mul_assoc, square, zero_mul, zero_mul]
  rw [mul_sub, sub_eq_zero] at hz
  rw [hz, shortSeries, pow_succ]
  ring

theorem shortSeries_support (e : ℕ) (he : 0 < e) (n : ℕ) :
    coeff n (shortSeries e) ≠ 0 ↔ n=1 ∨ n=e+1 := by
  rw [shortSeries, map_add, coeff_C_mul, coeff_X, coeff_X_pow]
  by_cases one : n=1
  · subst n; simp [he.ne']; decide
  by_cases second : n=e+1
  · subst n; simp [he.ne', show (2 : ZMod 4) ≠ 0 by decide]
  simp [one, second]


private theorem short_unique (e : ℕ) (T : PowerSeries (ZMod 4))
    (hT : T = X*(1+C 2*T^e)) : T = shortSeries e := by
  let Q : Polynomial (ZMod 4) := 1+Polynomial.C 2*Polynomial.X^e
  have fixed (A : PowerSeries (ZMod 4)) (hA : A=X*(1+C 2*A^e)) :
      A=X*Q.eval₂ C A := by
    simpa [Q,Polynomial.eval₂_add,Polynomial.eval₂_mul] using hA
  exact (solution_unique Q (fixed _ hT)).trans (solution_unique Q (fixed _ (shortSeries_fixed e))).symm

theorem family_support (e : ℕ) (he : 3<e) (heRep : ∃ k, e+1=repunitIndex 3 (k+1))
    (S : PowerSeries (ZMod 12)) (hS : S=X*(driver e).eval₂ C S) (n : ℕ) :
    coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex 3 (k+1) := by
  obtain ⟨h3,h4⟩ := source_forms e hS
  have support3 := reduced_three_support (map red3 S) h3 n
  have support4 : coeff n (map red4 S) ≠ 0 ↔ n=1 ∨ n=e+1 := by
    rw [short_unique e _ h4,shortSeries_support e (by omega) n]
  rw [coeff_map] at support3 support4
  constructor
  · intro hn
    by_cases three : red3 (coeff n S) = 0
    · have four : red4 (coeff n S) ≠ 0 := fun z =>
        hn ((jointly_injective_at_zero _).mp ⟨three,z⟩)
      rcases support4.mp four with h | h
      · exact ⟨0,h.trans (by decide)⟩
      · exact h ▸ heRep
    · exact support3.mp three
  · intro h nz
    exact (support3.mpr h) (by rw [nz,map_zero])

private theorem repunit_lower (k : ℕ) : k ≤ repunitIndex 3 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change k+1 ≤ 3*repunitIndex 3 k+1
    omega

/-- No finite degree cutoff bounds the non-binomial examples. Each witness
comes with its own uniquely defined source solution and its complete support. -/
theorem unbounded_nonbinomial_drivers (n : ℕ) :
    ∃ P : Polynomial (ZMod 12), n < P.natDegree ∧ P.coeff 0 = 1 ∧
      (∀ t : ZMod 12, P ≠ 1+Polynomial.C t*Polynomial.X^3) ∧
      (∃! S : PowerSeries (ZMod 12), S = X*P.eval₂ C S) ∧
      ∀ S : PowerSeries (ZMod 12), S=X*P.eval₂ C S →
        ∀ i, coeff i S ≠ 0 ↔ ∃ k, i=repunitIndex 3 (k+1) := by
  let e := 3*repunitIndex 3 (n+3)
  have low := repunit_lower (n+3)
  have he : 3<e := by dsimp [e]; omega
  have hen : n<e := by dsimp [e]; omega
  have hrep : ∃ k, e+1=repunitIndex 3 (k+1) := ⟨n+3,rfl⟩
  refine ⟨driver e, by rwa [driver_degree e he], ?_, not_cubic_binomial e he,
    existsUnique_pointed _, family_support e he hrep⟩
  simp [driver,Polynomial.coeff_X_pow]
  omega

#print axioms family_support
#print axioms unbounded_nonbinomial_drivers
end GovernedDiscovery.BeyondDegreeFamily
