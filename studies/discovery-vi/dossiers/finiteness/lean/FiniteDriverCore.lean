import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! Polynomiality of S=xP(S): two ring-theoretic criteria for the true source. -/
namespace GovernedDiscovery.FiniteDriver
variable {R : Type*} [CommRing R]
open PowerSeries

/-- Having finite coefficient support is the same as being a polynomial. -/
def IsPolynomialSeries (S : PowerSeries R) : Prop := ∃ Q : Polynomial R, S=Q

theorem polynomial_iff_eventually_zero (S : PowerSeries R) :
    IsPolynomialSeries S ↔ ∃ d, ∀ n>d, coeff n S=0 := by
  constructor
  · rintro ⟨Q,rfl⟩
    refine ⟨Q.natDegree,fun n h => ?_⟩
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt h
  · rintro ⟨d,h⟩
    refine ⟨S.trunc (d+1),?_⟩
    ext n
    rw [Polynomial.coeff_coe,coeff_trunc]
    split_ifs with hn
    · rfl
    · exact h n (by omega)

theorem coe_comp (P Q : Polynomial R) :
    ((P.comp Q : Polynomial R) : PowerSeries R)=P.eval₂ C (Q : PowerSeries R) := by
  rw [←Polynomial.eval₂_C_X_eq_coe,Polynomial.eval₂_comp,Polynomial.eval₂_C_X_eq_coe]

theorem polynomial_source (P Q : Polynomial R)
    (src : (Q : PowerSeries R)=X*P.eval₂ C (Q : PowerSeries R)) : Q=Polynomial.X*P.comp Q := by
  apply Polynomial.coe_injective R
  rw [Polynomial.coe_mul,Polynomial.coe_X,coe_comp]
  exact src

/-- In a domain, a polynomial solution of positive slope forces a constant driver. -/
theorem domain_obstruction {D : Type*} [CommRing D] [IsDomain D]
    (P Q : Polynomial D) (hc : P.coeff 0≠0) (src : Q=Polynomial.X*P.comp Q) :
    P.natDegree=0 := by
  have nz : P.comp Q≠0 := by
    intro z
    have qz : Q=0 := by rwa [z,mul_zero] at src
    rw [qz,Polynomial.comp_zero] at z
    exact hc (by simpa only [←Polynomial.coeff_zero_eq_eval_zero] using Polynomial.C_eq_zero.mp z)
  have deg := congrArg Polynomial.natDegree src
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero nz,Polynomial.natDegree_X,Polynomial.natDegree_comp] at deg
  by_contra h
  have le := Nat.le_mul_of_pos_left Q.natDegree (Nat.pos_of_ne_zero h)
  omega

/-- Polynomial Picard iteration, beginning with zero. -/
noncomputable def approx (P : Polynomial R) : ℕ → Polynomial R
  | 0 => 0
  | n+1 => Polynomial.X*P.comp (approx P n)

/-- A common scalar factor of the whole nonconstant part of P is gained at
every Picard step, for an arbitrary source solution over a commutative ring. -/
theorem error_divides (P Q : Polynomial R) (c t : R) (shape : P=Polynomial.C c+Polynomial.C t*Q)
    (S : PowerSeries R) (src : S=X*P.eval₂ C S) (n : ℕ) :
    (C t)^n ∣ S-(approx P n : PowerSeries R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T : PowerSeries R:=approx P n
    have diff : S-T ∣ Q.eval₂ C S-Q.eval₂ C T := by
      simpa only [Polynomial.eval_map] using Polynomial.sub_dvd_eval_sub S T (Q.map C)
    obtain ⟨u,hu⟩:=dvd_trans ih diff
    refine ⟨X*u,?_⟩
    have rhs : (approx P (n+1):PowerSeries R)=X*P.eval₂ C T := by
      simp only [approx,Polynomial.coe_mul,Polynomial.coe_X,coe_comp,T]
    rw [rhs]
    calc
      S-X*P.eval₂ C T = X*(C t*(Q.eval₂ C S-Q.eval₂ C T)) := by
        conv_lhs => lhs;rw [src]
        simp only [shape,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C]
        ring
      _ = _ := by rw [hu,pow_succ];ring

/-- A nilpotent common scalar yields the actual polynomial solution after
exactly n iterations whenever t^n=0. -/
theorem finite_of_nilpotent_factor (P Q : Polynomial R) (c t : R)
    (shape : P=Polynomial.C c+Polynomial.C t*Q) (S : PowerSeries R)
    (src : S=X*P.eval₂ C S) (n : ℕ) (nilp : t^n=0) :
    S=(approx P n : PowerSeries R) := by
  have d:=error_divides P Q c t shape S src n
  rw [←map_pow,nilp,map_zero,zero_dvd_iff] at d
  exact sub_eq_zero.mp d

#print axioms polynomial_iff_eventually_zero
#print axioms domain_obstruction
#print axioms finite_of_nilpotent_factor
end GovernedDiscovery.FiniteDriver
