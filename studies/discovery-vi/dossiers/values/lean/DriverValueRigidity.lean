import NonunitPolynomialSupport
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Equality and first discrepancies of implicit polynomial series at arbitrary slopes

For the unique solution S=xP(S), the observable input values in degrees j
are P(0)^j P_j. They give a complete invariant over any commutative ring,
even when the slope is nilpotent or is a zero divisor. The first discrepancy
of these invariants is copied with its sign and value one degree later.
-/

namespace GovernedDiscovery.DriverValueRigidity
open PowerSeries PolynomialRigidity NonunitPolynomial

variable {R : Type*} [CommRing R]

/-- A polynomial invariant intrinsic to the driver, with no slope choice. -/
noncomputable def signature (P : Polynomial R) : Polynomial R :=
  P.comp (Polynomial.C (P.coeff 0)*Polynomial.X)

theorem signature_coeff (P : Polynomial R) (j : ℕ) :
    (signature P).coeff j = (P.coeff 0)^j*P.coeff j := by
  rw [mul_comm ((P.coeff 0)^j)]
  simp [signature]

private theorem constant_eval (P : Polynomial R) {A : PowerSeries R} (ha : constantCoeff A=0) :
    constantCoeff (P.eval₂ C A) = P.coeff 0 := by
  rw [Polynomial.hom_eval₂,ha,Polynomial.eval₂_at_zero]
  simp

/-- At reference slope c, the difference factors as X times the weighted
residual evaluated on a monic-linear series, times a unit with constant 1. -/
theorem residual_factor (P Q : Polynomial R) (S T : PowerSeries R)
    (hS : S=X*P.eval₂ C S) (hT : T=X*Q.eval₂ C T) :
    let c := Q.coeff 0
    let V := solution (normalized c Q)
    let H := (P-Q).comp (Polynomial.C c*Polynomial.X)
    ∃ B : PowerSeries R, constantCoeff B=1 ∧ S-T = X*H.eval₂ C V*B := by
  let c := Q.coeff 0
  let V := solution (normalized c Q)
  let H := (P-Q).comp (Polynomial.C c*Polynomial.X)
  have ht : T=C c*V := factor_solution c Q rfl T hT
  have hH : P.eval₂ C T-Q.eval₂ C T=H.eval₂ C V := by
    dsimp only [H]
    rw [Polynomial.eval₂_comp,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_X,← ht,Polynomial.eval₂_sub]
  have diff : S-T ∣ P.eval₂ C S-P.eval₂ C T := by
    simpa only [Polynomial.eval_map] using Polynomial.sub_dvd_eval_sub S T (P.map C)
  obtain ⟨W,hW⟩ := diff
  have hd : S-T=X*(P.eval₂ C S-Q.eval₂ C T) := by
    simpa only [mul_sub] using congrArg₂ (·-·) hS hT
  have hmain : (S-T)*(1-X*W) = X*H.eval₂ C V := by
    calc (S-T)*(1-X*W) = (S-T)-X*((S-T)*W) := by ring
         _ = X*(P.eval₂ C S-Q.eval₂ C T)-X*(P.eval₂ C S-P.eval₂ C T) := by rw [← hW,hd]
         _ = X*(P.eval₂ C T-Q.eval₂ C T) := by ring
         _ = X*H.eval₂ C V := congrArg (X*·) hH
  have hunit0 : constantCoeff ((1 : PowerSeries R)-X*W)=1 := by simp
  have hunit : IsUnit ((1 : PowerSeries R)-X*W) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (hunit0 ▸ isUnit_one)
  obtain ⟨B,hB⟩ := hunit.exists_right_inv
  have hb : constantCoeff B=1 := by
    simpa only [map_mul,hunit0,one_mul,map_one] using congrArg constantCoeff hB
  refine ⟨B,hb,?_⟩
  calc S-T = (S-T)*((1-X*W)*B) := by rw [hB,mul_one]
       _ = X*H.eval₂ C V*B := by rw [← mul_assoc,hmain]

/-- Fixed reference slope version. The smaller coefficients need only agree
after multiplication by the corresponding slope powers. -/
theorem first_weighted_difference (P Q : Polynomial R) (S T : PowerSeries R)
    (hS : S=X*P.eval₂ C S) (hT : T=X*Q.eval₂ C T) (j : ℕ)
    (hsmall : ∀ i<j, (Q.coeff 0)^i * (P.coeff i-Q.coeff i)=0) :
    (∀ i≤j, coeff i S=coeff i T) ∧
      coeff (j+1) S-coeff (j+1) T = (Q.coeff 0)^j*(P.coeff j-Q.coeff j) := by
  let c := Q.coeff 0
  let V := solution (normalized c Q)
  let L := (normalized c Q).eval₂ C V
  let H := (P-Q).comp (Polynomial.C c*Polynomial.X)
  have hv : V = X*L := solution_equation _
  have hv0 : constantCoeff V=0 := by rw [hv,map_mul,constantCoeff_X,zero_mul]
  have hl : constantCoeff L=1 := (constant_eval (normalized c Q) hv0).trans (normalized_zero c Q)
  obtain ⟨B,hB,hd⟩ := residual_factor P Q S T hS hT
  change S-T=X*H.eval₂ C V*B at hd
  have hc (i : ℕ) : H.coeff i=c^i*(P.coeff i-Q.coeff i) := by
    rw [mul_comm (c^i)]
    simp [H,sub_mul]
  obtain ⟨A,hA⟩ := Polynomial.X_pow_dvd_iff.mpr (fun i hi => (hc i).trans (hsmall i hi))
  have ha0 : A.coeff 0=H.coeff j := by
    simpa only [Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self] using
      (congrArg (fun Y : Polynomial R => Y.coeff j) hA).symm
  let E := L^j * A.eval₂ C V * B
  have he0 : constantCoeff E=H.coeff j := by
    simp only [E,map_mul,map_pow,hl,one_pow,one_mul,hB,mul_one,constant_eval A hv0,ha0]
  have he : S-T=X^(j+1)*E := by
    rw [hd,hA,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow]
    rw [show V^j=(X*L)^j from congrArg (·^j) hv,mul_pow,pow_succ]
    dsimp only [E]
    ring
  constructor
  · intro i hi
    have hz : ¬ (j+1 ≤ i) := by omega
    exact sub_eq_zero.mp (by
      simpa only [map_sub,coeff_X_pow_mul',if_neg hz] using congrArg (coeff i) he)
  · simpa only [map_sub,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_constantCoeff,
      he0,hc] using congrArg (coeff (j+1)) he

/-- At the first differing coefficient of the two intrinsic signatures, the
solution difference equals the signed signature difference one index later. -/
theorem first_signature_difference (P Q : Polynomial R) (S T : PowerSeries R)
    (hS : S=X*P.eval₂ C S) (hT : T=X*Q.eval₂ C T) (j : ℕ)
    (hsmall : ∀ i<j, (signature P).coeff i=(signature Q).coeff i) :
    (∀ i≤j, coeff i S=coeff i T) ∧
      coeff (j+1) S-coeff (j+1) T=(signature P).coeff j-(signature Q).coeff j := by
  by_cases hz : j=0
  · subst j
    simpa [signature_coeff] using first_weighted_difference P Q S T hS hT 0 (by intro i hi; omega)
  · have hc : P.coeff 0=Q.coeff 0 := by
      simpa only [signature_coeff,pow_zero,one_mul] using hsmall 0 (by omega)
    have h (i : ℕ) (hi : i<j) : (Q.coeff 0)^i*(P.coeff i-Q.coeff i)=0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr (by simpa only [signature_coeff,hc] using hsmall i hi)
    simpa only [signature_coeff,hc,mul_sub] using first_weighted_difference P Q S T hS hT j h

theorem prefix_iff_signature (P Q : Polynomial R) (S T : PowerSeries R)
    (hS : S=X*P.eval₂ C S) (hT : T=X*Q.eval₂ C T) (j : ℕ) :
    (∀ i≤j, coeff i S=coeff i T) ↔
      ∀ i<j, (signature P).coeff i=(signature Q).coeff i := by
  refine ⟨?_,fun h => (first_signature_difference P Q S T hS hT j h).1⟩
  intro pref
  have aux (i : ℕ) (hi : i<j) : (signature P).coeff i=(signature Q).coeff i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hsmall (k : ℕ) (hk : k < i) := ih k hk (by omega)
      have h := (first_signature_difference P Q S T hS hT i hsmall).2
      rw [pref (i+1) (by omega),sub_self] at h
      exact sub_eq_zero.mp h.symm
  exact aux

theorem sources_eq_iff_signature (P Q : Polynomial R) (S T : PowerSeries R)
    (hS : S=X*P.eval₂ C S) (hT : T=X*Q.eval₂ C T) :
    S=T ↔ signature P=signature Q := by
  constructor
  · intro hs
    ext i
    exact (prefix_iff_signature P Q S T hS hT (i+1)).mp
      (fun k _ => congrArg (coeff k) hs) i (by omega)
  · intro hp
    ext i
    exact (prefix_iff_signature P Q S T hS hT i).mpr
      (fun k _ => congrArg (fun H : Polynomial R => H.coeff k) hp) i le_rfl

/-- Complete coefficientwise classification. The zeroth test compares the
slopes. Every higher test is a single multiplication in the original ring. -/
theorem solution_eq_iff_weighted (P Q : Polynomial R) :
    solution P=solution Q ↔
      ∀ j, (P.coeff 0)^j*P.coeff j=(Q.coeff 0)^j*Q.coeff j := by
  rw [sources_eq_iff_signature P Q _ _ (solution_equation P) (solution_equation Q),
    Polynomial.ext_iff]
  simp only [signature_coeff]

/-- Finite decision criterion with any common degree upper bound. -/
theorem solution_eq_iff_finite (P Q : Polynomial R) (d : ℕ)
    (hp : P.natDegree≤d) (hq : Q.natDegree≤d) :
    solution P=solution Q ↔
      ∀ j≤d, (P.coeff 0)^j*P.coeff j=(Q.coeff 0)^j*Q.coeff j := by
  rw [solution_eq_iff_weighted]
  constructor
  · exact fun h j _ => h j
  · intro h j
    by_cases hj : j≤d
    · exact h j hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<j),mul_zero,mul_zero]

/-- A finite Boolean test with no recursive solution-coefficient computation. -/
noncomputable def sameSolutionTest [DecidableEq R] (P Q : Polynomial R) : Bool :=
  (List.range (max P.natDegree Q.natDegree + 1)).all (fun j =>
    decide ((P.coeff 0)^j*P.coeff j=(Q.coeff 0)^j*Q.coeff j))

theorem sameSolutionTest_correct [DecidableEq R] (P Q : Polynomial R) :
    sameSolutionTest P Q = true ↔ solution P = solution Q := by
  rw [solution_eq_iff_finite P Q _ (Nat.le_max_left ..) (Nat.le_max_right ..)]
  simp [sameSolutionTest]

#print axioms first_weighted_difference
#print axioms first_signature_difference
#print axioms sources_eq_iff_signature
#print axioms solution_eq_iff_weighted
#print axioms solution_eq_iff_finite
#print axioms sameSolutionTest_correct
end GovernedDiscovery.DriverValueRigidity
