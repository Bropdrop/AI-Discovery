import ImplicitDiagonal

/-! The exact bivariate numerator and denominator used for Cartier decimation. -/
namespace GovernedDiscovery.BivariateSource
open Polynomial
variable {R : Type*} [CommRing R]
abbrev BV (R : Type*) := MvPowerSeries (Fin 2) R
abbrev BP (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R

noncomputable def rows (A : ℕ → Polynomial R) : BV R :=
  fun z => (A (z 0)).coeff (z 1)

@[simp] theorem at_row (A : ℕ → Polynomial R) (z : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff z (rows A) = (A (z 0)).coeff (z 1) := rfl

private theorem rows_C (A : ℕ → Polynomial R) (a : R) :
    rows A * MvPowerSeries.C a = rows (fun n => A n * C a) := by
  ext1 z
  rw [MvPowerSeries.coeff_mul_C,at_row,at_row,coeff_mul_C]

private theorem rows_ypow (A : ℕ → Polynomial R) (k : ℕ) :
    rows A * MvPowerSeries.X 1 ^ k = rows (fun n => A n * X^k) := by
  ext1 z
  simp only [MvPowerSeries.X_pow_eq,MvPowerSeries.coeff_mul_monomial,Finsupp.single_le_iff,at_row,
    at_row,coeff_mul_X_pow']
  simp [Finsupp.tsub_apply]

noncomputable def embedY (P : Polynomial R) : BP R := P.eval₂ MvPolynomial.C (MvPolynomial.X 1)

private theorem embed_coe (P : Polynomial R) :
    ((embedY P : BP R) : BV R)=P.eval₂ MvPowerSeries.C (MvPowerSeries.X 1) := by
  change MvPolynomial.coeToMvPowerSeries.ringHom (P.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · ext a; simp
  · exact MvPolynomial.coe_X _

theorem rows_mul (A : ℕ → Polynomial R) (P : Polynomial R) :
    rows A * (embedY P : BV R) = rows (fun n => A n * P) := by
  rw [embed_coe]
  induction P using Polynomial.induction_on' generalizing A with
  | add P Q hp hq =>
    rw [eval₂_add,mul_add,hp,hq]
    ext1 z
    simp [mul_add]
  | monomial n a =>
    rw [eval₂_monomial,← mul_assoc,rows_C,rows_ypow,← C_mul_X_pow_eq_monomial]
    simp only [mul_assoc]

theorem rows_shift (A : ℕ → Polynomial R) :
    rows A * MvPowerSeries.X 0 = rows (fun n => if n=0 then 0 else A (n-1)) := by
  ext1 z
  simp only [MvPowerSeries.X,MvPowerSeries.coeff_mul_monomial,Finsupp.single_le_iff,at_row]
  by_cases hz : z 0 = 0 <;> simp [hz, Finsupp.tsub_apply, Nat.one_le_iff_ne_zero]

noncomputable def constRow (P : Polynomial R) (n : ℕ) : Polynomial R := if n=0 then P else 0

private theorem rows_one : rows (constRow (1 : Polynomial R)) = 1 := by
  ext1 z
  have zero : z=0 ↔ z 0=0 ∧ z 1=0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨a,b⟩
      ext i
      fin_cases i <;> assumption
  rw [at_row,MvPowerSeries.coeff_one]
  by_cases a : z 0=0 <;> simp [constRow, a, zero, coeff_one]

private theorem embed_row (P : Polynomial R) : (embedY P : BV R) = rows (constRow P) := by
  have h:=rows_mul (constRow (1:Polynomial R)) P
  rw [rows_one,one_mul] at h
  rw [h]
  congr 1
  funext n
  by_cases hn : n=0 <;> simp [constRow,hn]

noncomputable def denominator (P : Polynomial R) : BP R := 1 - embedY P * MvPolynomial.X 0
noncomputable def numerator (P : Polynomial R) : BP R :=
  embedY X - embedY (X^2*derivative P) * MvPolynomial.X 0

/-- The bivariate series with the required diagonal satisfies FQ=N literally. -/
theorem rational_source (P : Polynomial ℤ) :
    rows (fun n => X*ImplicitDiagonal.row P n) * (denominator P : BV ℤ) = (numerator P : BV ℤ) := by
  let f := MvPolynomial.coeToMvPowerSeries.ringHom (σ:=Fin 2) (R:=ℤ)
  change _ * f (1-embedY P*MvPolynomial.X 0) =
    f (embedY X-embedY (X^2*derivative P)*MvPolynomial.X 0)
  have fx : f (MvPolynomial.X 0) = MvPowerSeries.X 0 := MvPolynomial.coe_X _
  have fp (H : Polynomial ℤ) : f (embedY H) = (embedY H : BV ℤ) := rfl
  simp only [map_sub,map_one,map_mul,mul_sub,mul_one,← mul_assoc,fx,fp]
  rw [rows_mul,rows_shift,embed_row,embed_row,rows_shift]
  ext1 z
  simp only [map_sub,at_row]
  cases h : z 0 with
  | zero => simp [constRow,ImplicitDiagonal.row]
  | succ n =>
    cases n with
    | zero =>
      simp [constRow,ImplicitDiagonal.row,mul_sub,pow_two,mul_assoc]
    | succ n =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,constRow,coeff_zero,sub_zero,
        ImplicitDiagonal.row]
      rw [← Polynomial.coeff_sub]
      have cancel : X*(P^(n+1)*(P-X*derivative P)) -
          X*(P^n*(P-X*derivative P))*P = 0 := by rw [pow_succ]; ring
      rw [cancel,coeff_zero]

/-- Direct correspondence to the diagonal for the series given by the original equation. -/
theorem diagonal_value (P : Polynomial ℤ) {S : PowerSeries ℤ}
    (hS : S=PowerSeries.X*P.eval₂ PowerSeries.C S) (z : Fin 2 →₀ ℕ) (n : ℕ)
    (h0 : z 0=n) (h1 : z 1=n) :
    MvPowerSeries.coeff z (rows (fun k => X*ImplicitDiagonal.row P k)) = PowerSeries.coeff n S := by
  rw [at_row,h0,h1, ImplicitDiagonal.source_diagonal P hS]

#print axioms rational_source
#print axioms diagonal_value
end GovernedDiscovery.BivariateSource
