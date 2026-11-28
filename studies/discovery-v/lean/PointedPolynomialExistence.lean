import PolynomialRigidity

/-!
# Constructing the solution by successive substitution

One substitution gains one coefficient of precision over every commutative
ring. The degree-n coefficient of the (n+1)st approximation therefore gives
the unique formal solution. There is no hypothesis on the multiplier.
-/

namespace GovernedDiscovery.PolynomialRigidity

open PowerSeries
variable {R : Type*} [CommRing R]

noncomputable def approximation (P : Polynomial R) : ℕ → PowerSeries R
  | 0 => 0
  | n+1 => X * P.eval₂ C (approximation P n)

/-- One application of the implicit operator gains one power of X. -/
theorem gains_one (P : Polynomial R) (U V : PowerSeries R) (n : ℕ)
    (h : X^n ∣ U-V) :
    X^(n+1) ∣ X*P.eval₂ C U - X*P.eval₂ C V := by
  obtain ⟨B,hB⟩ := h
  have he : U-V ∣ P.eval₂ C U - P.eval₂ C V := by
    simpa only [Polynomial.eval_map] using Polynomial.sub_dvd_eval_sub U V (P.map C)
  obtain ⟨W,hW⟩ := he
  use B*W
  rw [← mul_sub,hW,hB,pow_succ]
  ring

theorem approximation_step (P : Polynomial R) (n : ℕ) :
    X^n ∣ approximation P (n+1)-approximation P n := by
  induction n with
  | zero => simp
  | succ n ih => exact gains_one P _ _ n ih

theorem coefficient_stable (P : Polynomial R) (i m : ℕ) (hm : i+1≤m) :
    coeff i (approximation P m) = coeff i (approximation P (i+1)) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h := X_pow_dvd_iff.mp (approximation_step P m) i (by omega)
    rw [map_sub, sub_eq_zero] at h
    exact h.trans ih

noncomputable def solution (P : Polynomial R) : PowerSeries R :=
  PowerSeries.mk fun i => coeff i (approximation P (i+1))

theorem solution_accuracy (P : Polynomial R) (n : ℕ) :
    X^n ∣ solution P - approximation P n := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,sub_eq_zero,solution,coeff_mk]
  exact (coefficient_stable P i n (by omega)).symm

theorem solution_equation (P : Polynomial R) :
    solution P = X * P.eval₂ C (solution P) := by
  ext i
  have delta := gains_one P (solution P) (approximation P i) i (solution_accuracy P i)
  have h := X_pow_dvd_iff.mp delta i (by omega)
  rw [map_sub,sub_eq_zero] at h
  simpa only [solution, coeff_mk, approximation] using h.symm

theorem solution_unique (P : Polynomial R) {T : PowerSeries R}
    (hT : T = X * P.eval₂ C T) : T = solution P := by
  ext i
  exact (first_difference_general hT (solution_equation P) i (fun _ _ => rfl)).1 i le_rfl

theorem existsUnique_pointed (P : Polynomial R) : ∃! S : PowerSeries R, S = X * P.eval₂ C S :=
  ⟨solution P, solution_equation P, fun _ => solution_unique P⟩

/-- Existence and uniqueness with constant term one, in the usual OEIS convention. -/
theorem existsUnique_at_one (P : Polynomial R) :
    ∃! A : PowerSeries R, A = 1 + X * P.eval₂ C A := by
  let Q := P.comp (Polynomial.X+1)
  let S := solution Q
  have hs : S = X*P.eval₂ C (S+1) := by
    simpa only [Q, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using solution_equation Q
  refine ⟨S+1, ?_, ?_⟩
  · calc S+1 = X*P.eval₂ C (S+1)+1 := congrArg (·+1) hs
         _ = _ := add_comm _ _
  · intro A hA
    have h : A-1 = S := solution_unique Q (translate_fixed hA)
    exact sub_eq_iff_eq_add.mp h

#print axioms gains_one
#print axioms solution_equation
#print axioms existsUnique_pointed
#print axioms existsUnique_at_one

end GovernedDiscovery.PolynomialRigidity
