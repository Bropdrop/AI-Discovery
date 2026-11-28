import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Reading discrepancies from a cleared candidate-branch residual

An implicit source U=xF(U) is compared with a candidate T=xG(T).  If a
power of G(T) times the residual F(T)-G(T) equals N(T), the first nonzero
coefficient of N reappears one position later in U-T.  F can depend on x.
-/

namespace GovernedDiscovery.BivariateRigidity
open PowerSeries

variable {R : Type*} [CommRing R]
variable {F : PowerSeries R → PowerSeries R} {G N : Polynomial R}
variable {U T : PowerSeries R} {D : ℕ}

private theorem constant_eval (P : Polynomial R) (h : constantCoeff T = 0) :
    constantCoeff (P.eval₂ C T) = P.coeff 0 := by
  rw [Polynomial.hom_eval₂,h,Polynomial.eval₂_at_zero]
  simp

/-- The complete difference equals x times the residual polynomial evaluated
at T, multiplied by a unit with constant coefficient one. -/
theorem difference_factor (hU : U = X * F U) (hT : T = X * G.eval₂ C T)
    (hOne : G.coeff 0 = 1) (hdvd : U-T ∣ F U - F T)
    (hN : (G.eval₂ C T)^D * (F T - G.eval₂ C T) = N.eval₂ C T) :
    ∃ B : PowerSeries R, constantCoeff B = 1 ∧ U-T = X*N.eval₂ C T*B := by
  let V := G.eval₂ C T
  obtain ⟨W,hW⟩ := hdvd
  have h0 : constantCoeff T = 0 := by
    calc constantCoeff T = constantCoeff (X*G.eval₂ C T) := congrArg constantCoeff hT
         _ = 0 := by simp
  have hV : constantCoeff V = 1 := (constant_eval G h0).trans hOne
  have d : U-T = X*(F U - V) := by
    simpa only [mul_sub] using congrArg₂ (·-·) hU hT
  let H := V^D*(1-X*W)
  have hH : constantCoeff H = 1 := by simp [H,hV]
  have unit : IsUnit H := MvPowerSeries.isUnit_iff_constantCoeff.mpr (hH ▸ isUnit_one)
  obtain ⟨B,hB⟩ := unit.exists_right_inv
  have hB0 : constantCoeff B = 1 := by
    simpa only [map_mul,hH,one_mul,map_one] using congrArg constantCoeff hB
  have cleared : (U-T)*H = X*N.eval₂ C T := by
    calc (U-T)*H = ((U-T) - X*((U-T)*W))*V^D := by dsimp only [H]; ring
         _ = (X*(F U - V) - X*(F U - F T))*V^D := by rw [← hW,d]
         _ = X*(V^D*(F T - V)) := by ring
         _ = X*N.eval₂ C T := congrArg (X*·) hN
  refine ⟨B,hB0,?_⟩
  calc U-T = (U-T)*(H*B) := by rw [hB,mul_one]
       _ = X*N.eval₂ C T*B := by rw [← mul_assoc,cleared]

/-- Vanishing residual coefficients up to j-1, followed by a coefficient c,
force the first j+1 solution coefficients to agree and the next difference to be c. -/
theorem cleared_first_discrepancy (hU : U = X * F U) (hT : T = X * G.eval₂ C T)
    (hOne : G.coeff 0 = 1) (hdvd : U-T ∣ F U - F T)
    (hN : (G.eval₂ C T)^D * (F T - G.eval₂ C T) = N.eval₂ C T)
    (j : ℕ) (hsmall : ∀ i < j, N.coeff i = 0) :
    (∀ i ≤ j, coeff i U = coeff i T) ∧ coeff (j+1) U - coeff (j+1) T = N.coeff j := by
  obtain ⟨B,hB,hd⟩ := difference_factor hU hT hOne hdvd hN
  obtain ⟨Q,hQ⟩ := Polynomial.X_pow_dvd_iff.mpr hsmall
  let V := G.eval₂ C T
  let H := V^j*Q.eval₂ C T*B
  have h0 : constantCoeff T = 0 := by
    calc constantCoeff T = constantCoeff (X*G.eval₂ C T) := congrArg constantCoeff hT
         _ = 0 := by simp
  have hV : constantCoeff V = 1 := (constant_eval G h0).trans hOne
  have hQ0 : Q.coeff 0 = N.coeff j := by
    simpa only [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
      using (congrArg (fun P : Polynomial R => P.coeff j) hQ).symm
  have hH : constantCoeff H = N.coeff j := by
    simp only [H,map_mul,map_pow,hV,one_pow,one_mul,hB,mul_one,constant_eval Q h0,hQ0]
  have he : U-T = X^(j+1)*H := by
    rw [hd,hQ,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow]
    rw [show T^j=(X*V)^j from congrArg (·^j) hT,mul_pow,pow_succ]
    dsimp only [H]
    ring
  constructor
  · intro i hi
    have hc := congrArg (coeff i) he
    exact sub_eq_zero.mp (by
      simpa only [map_sub, coeff_X_pow_mul', if_neg (by omega : ¬ (j+1 ≤ i))] using hc)
  · simpa only [map_sub, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff,hH] using congrArg (coeff (j+1)) he

/-- Equality holds exactly when the eliminant is the zero *polynomial*,
rather than merely vanishing at each scalar of the finite base ring. -/
theorem cleared_equal_iff (hU : U = X * F U) (hT : T = X * G.eval₂ C T)
    (hOne : G.coeff 0 = 1) (hdvd : U-T ∣ F U - F T)
    (hN : (G.eval₂ C T)^D * (F T - G.eval₂ C T) = N.eval₂ C T) :
    U = T ↔ N = 0 := by
  constructor
  · intro he
    have all (j : ℕ) : N.coeff j = 0 := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have hj := (cleared_first_discrepancy hU hT hOne hdvd hN j ih).2
        simpa only [he,sub_self] using hj.symm
    ext j
    simp [all]
  · intro hn
    obtain ⟨B,_,h⟩ := difference_factor hU hT hOne hdvd hN
    exact sub_eq_zero.mp (by simpa [hn] using h)

#print axioms difference_factor
#print axioms cleared_first_discrepancy
#print axioms cleared_equal_iff
end GovernedDiscovery.BivariateRigidity
