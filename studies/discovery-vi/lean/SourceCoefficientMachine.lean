import BivariateSourceDiagonal
import CartierStateBound
import Mathlib.Computability.DFA

/-! An exact finite digit machine for every polynomial implicit source,
including arbitrary constant slopes and arbitrary prime powers. -/
namespace GovernedDiscovery.SourceCoefficientMachine
open BivariateSource MultivariateCartier PolynomialRigidity
variable {R R' : Type*} [CommRing R] [CommRing R']

/-- Mapping coefficients commutes with solving the pointed implicit equation. -/
theorem map_solution (f : R →+* R') (P : Polynomial R) :
    PowerSeries.map f (solution P)=solution (P.map f) := by
  apply solution_unique
  have h := congrArg (PowerSeries.map f) (solution_equation P)
  rw [map_mul,PowerSeries.map_X,Polynomial.hom_eval₂] at h
  rw [Polynomial.eval₂_map]
  have maps : (PowerSeries.map f).comp PowerSeries.C = PowerSeries.C.comp f :=
    RingHom.ext (fun r => PowerSeries.map_C f r)
  rwa [maps] at h

private theorem map_embed (f : R →+* R') (P : Polynomial R) :
    MvPolynomial.map f (embedY P)=embedY (P.map f) := by
  rw [embedY,embedY,Polynomial.hom_eval₂,Polynomial.eval₂_map,MvPolynomial.map_X]
  have maps : (MvPolynomial.map f).comp (MvPolynomial.C (σ:=Fin 2)) = MvPolynomial.C.comp f :=
    RingHom.ext (fun r => MvPolynomial.map_C f r)
  rw [maps]

private theorem map_denominator (f : R →+* R') (P : Polynomial R) :
    MvPolynomial.map f (denominator P)=denominator (P.map f) := by
  simp only [denominator,map_sub,map_one,map_mul,map_embed,MvPolynomial.map_X]

private theorem map_numerator (f : R →+* R') (P : Polynomial R) :
    MvPolynomial.map f (numerator P)=numerator (P.map f) := by
  simp only [numerator,map_sub,map_mul,map_embed,MvPolynomial.map_X,Polynomial.map_X,
    Polynomial.map_pow,Polynomial.map_mul,Polynomial.derivative_map]

private theorem map_bivariate_poly (f : R →+* R') (P : BP R) :
    MvPowerSeries.map f (P : BV R) = ((MvPolynomial.map f P : BP R') : BV R') := by
  ext n
  rw [MvPowerSeries.coeff_map,MvPolynomial.coeff_coe,MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map]

private theorem denominator_constant (P : Polynomial R) :
    MvPowerSeries.constantCoeff (denominator P : BV R)=1 := by
  let g := MvPolynomial.coeToMvPowerSeries.ringHom (σ:=Fin 2) (R:=R)
  change MvPowerSeries.constantCoeff (g (1-embedY P*MvPolynomial.X 0))=1
  rw [map_sub,map_one,map_mul]
  change MvPowerSeries.constantCoeff (1-(embedY P : BV R)*((MvPolynomial.X 0 : BP R) : BV R))=1
  rw [MvPolynomial.coe_X,map_sub,map_one,map_mul,MvPowerSeries.constantCoeff_X,mul_zero,sub_zero]

/-- Every modular implicit source has the explicit bivariate numerator and denominator,
and its coefficient sequence is the diagonal of their formal quotient. -/
theorem source_rational (q : ℕ) (P : Polynomial (ZMod q)) (S : PowerSeries (ZMod q))
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) :
    ∃ A : BV (ZMod q), A*(denominator P : BV (ZMod q))=(numerator P : BV (ZMod q)) ∧
      ∀ n, MvPowerSeries.coeff (diagonalExponent n) A = PowerSeries.coeff n S := by
  let f := Int.castRingHom (ZMod q)
  obtain ⟨L, rfl⟩ := Polynomial.map_surjective f ZMod.intCast_surjective P
  let U := rows (fun i => Polynomial.X*ImplicitDiagonal.row L i)
  refine ⟨MvPowerSeries.map f U, ?_, ?_⟩
  · have e := congrArg (MvPowerSeries.map f) (rational_source L)
    rw [map_mul,map_bivariate_poly,map_bivariate_poly,map_denominator,map_numerator] at e
    exact e
  · intro n
    have h := diagonal_value L (solution_equation L) (diagonalExponent n) n rfl rfl
    rw [MvPowerSeries.coeff_map,show MvPowerSeries.coeff (diagonalExponent n) U =
      PowerSeries.coeff n (solution L) from h,← PowerSeries.coeff_map,map_solution,
      ← solution_unique (L.map f) hS]

/-- The concrete numerator machine computes every coefficient of the source over
a prime power, uniformly on all digit words, including redundant high zeros. -/
theorem source_coefficients (p : ℕ) (hp : p.Prime) (k : ℕ)
    (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) :
    let b := boxBound (p^k) (numerator P) (denominator P)
    ∃ start : BoxState (ZMod (p^(k+1))) b,
      Finite (BoxState (ZMod (p^(k+1))) b) ∧ ∀ w : List (Fin p),
      MvPolynomial.coeff 0 ((w.foldl (boxStep p (p^k) b (denominator P)) start).val) =
        PowerSeries.coeff (Nat.ofDigits p (w.map Fin.val)) S := by
  obtain ⟨A, hA, hdiag⟩ := source_rational (p^(k+1)) P S hS
  obtain ⟨initial, finite, correct⟩ := finite_rational_diagonal p hp k (numerator P)
    (denominator P) A (denominator_constant P) hA
  exact ⟨initial,finite,fun w => (correct w).trans (hdiag _)⟩

/-- A finite DFA reads arbitrary base-p digit words and recognizes precisely
the nonzero coefficients of the given solution, with an explicit state bound. -/
theorem source_dfa (p : ℕ) (hp : p.Prime) (k : ℕ)
    (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) :
    let b := boxBound (p^k) (numerator P) (denominator P)
    ∃ M : DFA (Fin p) (BoxState (ZMod (p^(k+1))) b),
      Nat.card (BoxState (ZMod (p^(k+1))) b) ≤ (p^(k+1))^((b+1)^2) ∧
      ∀ w : List (Fin p), w∈M.accepts ↔ PowerSeries.coeff (Nat.ofDigits p (w.map Fin.val)) S≠0 := by
  let _ : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨start,_,correct⟩ := source_coefficients p hp k P S hS
  refine ⟨⟨boxStep p (p^k) _ (denominator P), start, {s | MvPolynomial.coeff 0 s.val ≠ 0}⟩,
    box_state_card_le .., ?_⟩
  intro w
  change MvPolynomial.coeff 0 ((w.foldl _ start).val)≠0 ↔ _
  rw [correct w]

#print axioms map_solution
#print axioms source_rational
#print axioms source_coefficients
#print axioms source_dfa
end GovernedDiscovery.SourceCoefficientMachine
