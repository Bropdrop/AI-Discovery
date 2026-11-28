import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-!
# The first difference of two implicit polynomial series

For solutions `S = X Φ(S)` and `T = X Ψ(T)` over a commutative ring,
agreement of the polynomial multipliers in degrees below `j` implies agreement
of the solutions through degree `j`. At the next degree the multiplier
difference is multiplied by `(Ψ.coeff 0)^j`. In particular the finite
coefficient prefixes correspond exactly when the reference multiplier is
normalized. No division or cancellation in the coefficient ring occurs.
-/

namespace GovernedDiscovery.PolynomialRigidity

open PowerSeries
variable {R : Type*} [CommRing R]
variable {Φ Ψ : Polynomial R} {S T : PowerSeries R}

private theorem eval_difference_dvd (P : Polynomial R) (U V : PowerSeries R) :
    U-V ∣ P.eval₂ C U - P.eval₂ C V := by
  simpa only [Polynomial.eval_map] using Polynomial.sub_dvd_eval_sub U V (P.map C)

private theorem constant_eval (P : Polynomial R) {U : PowerSeries R} (hu : constantCoeff U = 0) :
    constantCoeff (P.eval₂ C U) = P.coeff 0 := by
  rw [Polynomial.hom_eval₂, hu, Polynomial.eval₂_at_zero]
  simp

private theorem solve_difference (D A W : PowerSeries R) (n : ℕ)
    (he : D = X^n * A + X*D*W) :
    (∀ i < n, coeff i D = 0) ∧ coeff n D = constantCoeff A := by
  have by_degree (k : ℕ) (hk : k ≤ n) : X^k ∣ D := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨u,hu⟩ := ih (by omega)
      rw [he]
      apply dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow X hk) _)
      use u*W
      rw [hu, pow_succ]
      ring
  have hd := by_degree n le_rfl
  refine ⟨X_pow_dvd_iff.mp hd, ?_⟩
  obtain ⟨u,hu⟩ := hd
  have hnext : X^(n+1) ∣ X*D*W := by
    use u*W
    rw [hu,pow_succ]
    ring
  have hz := X_pow_dvd_iff.mp hnext n (by omega)
  have hc := congrArg (coeff n) he
  simpa only [map_add, hz, add_zero, coeff_X_pow_mul', if_pos le_rfl,
    Nat.sub_self, coeff_zero_eq_constantCoeff] using hc

/-- The non-normalized triangular law, valid even for zero divisors and
vanishing linear coefficients. The identity at the next degree is signed. -/
theorem first_difference_general
    (hS : S = X * Φ.eval₂ C S) (hT : T = X * Ψ.eval₂ C T)
    (j : ℕ) (hprefix : ∀ i < j, Φ.coeff i = Ψ.coeff i) :
    (∀ i ≤ j, coeff i S = coeff i T) ∧
    coeff (j+1) S - coeff (j+1) T = (Ψ.coeff 0)^j * (Φ.coeff j - Ψ.coeff j) := by
  have hdiv : Polynomial.X^j ∣ Φ-Ψ := Polynomial.X_pow_dvd_iff.mpr (by
    intro i hi
    rw [Polynomial.coeff_sub, hprefix i hi,sub_self])
  obtain ⟨Q,hQ⟩ := hdiv
  have hcQ : Q.coeff 0 = Φ.coeff j - Ψ.coeff j := by
    have q := congrArg (fun P : Polynomial R => P.coeff j) hQ
    simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self] using q.symm
  obtain ⟨W,hW⟩ := eval_difference_dvd Φ S T
  let V := Ψ.eval₂ C T
  let U := Q.eval₂ C T
  have h0 : constantCoeff T = 0 := by
    calc constantCoeff T = constantCoeff (X * Ψ.eval₂ C T) := congrArg constantCoeff hT
         _ = 0 := by simp
  have ht : T = X*V := hT
  have hdelta : Φ.eval₂ C T - Ψ.eval₂ C T = T^j*U := by
    rw [← Polynomial.eval₂_sub, hQ]
    simp [U]
  have he : S-T = X^(j+1)*(V^j*U)+X*(S-T)*W := by
    calc S-T = X*(Φ.eval₂ C S - Ψ.eval₂ C T) := by
           conv_lhs => rw [hS,hT]
           ring
         _ = X*((Φ.eval₂ C T - Ψ.eval₂ C T)+(S-T)*W) := by rw [← hW]; ring
         _ = X^(j+1)*(V^j*U)+X*(S-T)*W := by
           rw [hdelta]
           rw [show T^j=(X*V)^j from congrArg (·^j) ht, mul_pow, pow_succ]
           ring
  obtain ⟨lo,hi⟩ := solve_difference (S-T) (V^j*U) W (j+1) he
  constructor
  · intro i hi
    exact sub_eq_zero.mp (by simpa only [map_sub] using lo i (by omega))
  · simpa only [map_sub, map_mul, map_pow, V, U, constant_eval Ψ h0, constant_eval Q h0,
      hcQ] using hi

/-- For a normalized reference multiplier, the first difference is copied
unchanged one degree later. The statement includes equal coefficients at j. -/
theorem first_discrepancy (hS : S = X * Φ.eval₂ C S) (hT : T = X * Ψ.eval₂ C T)
    (hOne : Ψ.coeff 0 = 1) (j : ℕ) (hprefix : ∀ i < j, Φ.coeff i = Ψ.coeff i) :
    (∀ i ≤ j, coeff i S = coeff i T) ∧
    coeff (j+1) S - coeff (j+1) T = Φ.coeff j - Ψ.coeff j := by
  simpa [hOne] using first_difference_general hS hT j hprefix

/-- Every finite prefix is reflected when multiplication by the reference
constant coefficient is injective. The element need not be a unit. -/
theorem prefix_iff_of_regular (hS : S = X * Φ.eval₂ C S) (hT : T = X * Ψ.eval₂ C T)
    (hreg : IsLeftRegular (Ψ.coeff 0)) (j : ℕ) :
    (∀ i ≤ j, coeff i S = coeff i T) ↔ (∀ i < j, Φ.coeff i = Ψ.coeff i) := by
  refine ⟨?_, fun h => (first_difference_general hS hT j h).1⟩
  intro h
  have aux (k : ℕ) (hk : k ≤ j) : ∀ i < k, Φ.coeff i = Ψ.coeff i := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hp := ih (by omega)
      intro i hi
      by_cases he : i = k
      · subst i
        have hv := (first_difference_general hS hT k hp).2
        rw [h (k+1) hk, sub_self] at hv
        exact sub_eq_zero.mp ((isLeftRegular_iff_right_eq_zero_of_mul.mp
          (IsLeftRegular.pow k hreg)) _ hv.symm)
      · exact hp i (by omega)
  exact aux j le_rfl

theorem prefix_iff_of_unit (hS : S = X * Φ.eval₂ C S) (hT : T = X * Ψ.eval₂ C T)
    (hUnit : IsUnit (Ψ.coeff 0)) (j : ℕ) :
    (∀ i ≤ j, coeff i S = coeff i T) ↔ (∀ i < j, Φ.coeff i = Ψ.coeff i) :=
  prefix_iff_of_regular hS hT hUnit.isRegular.left j

theorem prefix_iff (hS : S = X * Φ.eval₂ C S) (hT : T = X * Ψ.eval₂ C T)
    (hOne : Ψ.coeff 0 = 1) (j : ℕ) :
    (∀ i ≤ j, coeff i S = coeff i T) ↔ (∀ i < j, Φ.coeff i = Ψ.coeff i) :=
  prefix_iff_of_unit hS hT (hOne ▸ isUnit_one) j

theorem rigidity_iff_of_unit (hS : S = X * Φ.eval₂ C S) (hT : T = X * Ψ.eval₂ C T)
    (hUnit : IsUnit (Ψ.coeff 0)) : S = T ↔ Φ = Ψ := by
  constructor
  · intro h
    ext i
    exact (prefix_iff_of_unit hS hT hUnit (i+1)).mp (fun k _ => congrArg (coeff k) h) i (by omega)
  · intro h
    ext i
    exact (first_difference_general hS hT i (fun k _ => congrArg (fun P : Polynomial R => P.coeff k) h)).1 i le_rfl

/-- Translate an original equation with constant term one to pointed form. -/
theorem translate_fixed {P : Polynomial R} {A : PowerSeries R}
    (hA : A = 1 + X * P.eval₂ C A) :
    A-1 = X * (P.comp (Polynomial.X+1)).eval₂ C (A-1) := by
  rw [Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, sub_add_cancel]
  exact sub_eq_iff_eq_add.mpr (hA.trans (add_comm _ _))

/-- The first discrepancy theorem for the usual equations A = 1 + X Φ(A),
with the original polynomial coefficients taken after translation Y ↦ Y+1. -/
theorem first_discrepancy_at_one {A B : PowerSeries R}
    (hA : A = 1 + X * Φ.eval₂ C A) (hB : B = 1 + X * Ψ.eval₂ C B)
    (hOne : Ψ.eval 1 = 1) (j : ℕ)
    (hprefix : ∀ i < j, (Φ.comp (Polynomial.X+1)).coeff i =
      (Ψ.comp (Polynomial.X+1)).coeff i) :
    (∀ i ≤ j, coeff i A = coeff i B) ∧
    coeff (j+1) A - coeff (j+1) B =
      (Φ.comp (Polynomial.X+1)).coeff j - (Ψ.comp (Polynomial.X+1)).coeff j := by
  have h0 : (Ψ.comp (Polynomial.X+1)).coeff 0 = 1 := by
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] using hOne
  obtain ⟨lo,hi⟩ := first_discrepancy (translate_fixed hA) (translate_fixed hB) h0 j hprefix
  constructor
  · intro i hil
    simpa only [map_sub, sub_left_inj] using lo i hil
  · simpa only [map_sub, sub_sub_sub_cancel_right] using hi

/-- Equality at every coefficient forces equality of the original (unshifted)
polynomials when the reference value at one is a unit. -/
theorem rigidity_at_one {A B : PowerSeries R}
    (hA : A = 1 + X * Φ.eval₂ C A) (hB : B = 1 + X * Ψ.eval₂ C B)
    (hUnit : IsUnit (Ψ.eval 1)) : A = B ↔ Φ = Ψ := by
  have h0 : IsUnit ((Ψ.comp (Polynomial.X+1)).coeff 0) := by
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] using hUnit
  have ht := rigidity_iff_of_unit (translate_fixed hA) (translate_fixed hB) h0
  constructor
  · intro hab
    have eq := ht.mp (congrArg (·-1) hab)
    have undo := congrArg (fun P : Polynomial R => P.comp (Polynomial.X-1)) eq
    simpa [Polynomial.comp_assoc] using undo
  · intro h
    exact sub_left_inj.mp (ht.mpr (congrArg (fun P : Polynomial R => P.comp (Polynomial.X+1)) h))

/-- Sharp uniform condition on the reference constant. If c has a nonzero
annihilator a, the multipliers c and c+aY give the very same solution Xc. -/
theorem detects_multipliers_iff_regular (c : R) :
    (∀ (P Q : Polynomial R) (U : PowerSeries R), Q.coeff 0 = c →
      U = X*P.eval₂ C U → U = X*Q.eval₂ C U → P = Q) ↔ IsLeftRegular c := by
  constructor
  · intro all
    apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
    intro a ha
    let P := Polynomial.C c
    let Q := P + Polynomial.C a * Polynomial.X
    let U := (X : PowerSeries R)*C c
    have hP : U = X*P.eval₂ C U := by simp [U,P]
    have ann : C a*(C c : PowerSeries R) = 0 := by rw [← map_mul, mul_comm, ha, map_zero]
    have hQ : U = X*Q.eval₂ C U := by
      simp only [Q, P, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X, U]
      rw [show C a*(X*C c) = X*(C a*C c) by ring, ann, mul_zero, add_zero]
    have eq := all P Q U (by simp [P,Q]) hP hQ
    have hc := congrArg (fun B : Polynomial R => B.coeff 1) eq
    simpa [P,Q] using hc.symm
  · intro hc P Q U h0 hP hQ
    ext i
    exact (prefix_iff_of_regular hP hQ (h0 ▸ hc) (i+1)).mp (fun _ _ => rfl) i (by omega)

#print axioms detects_multipliers_iff_regular
#print axioms first_difference_general
#print axioms first_discrepancy
#print axioms prefix_iff_of_unit
#print axioms rigidity_iff_of_unit
#print axioms first_discrepancy_at_one
#print axioms rigidity_at_one

end GovernedDiscovery.PolynomialRigidity
