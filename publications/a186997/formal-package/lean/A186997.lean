import A186997Resolution

/-! Peter Bala's two 2016 conjectures for the series in OEIS A186997.
The valuation is written using Mathlib's natural prime-factorization exponent.
The nonvanishing assertion makes this the usual finite 2-adic order. -/

namespace A186997
open PowerSeries

/-- Every integral series satisfying Hanna's generating equation obeys both exact
Catalan valuation formulas. The odd-index formula includes n=0. -/
theorem bala (A : PowerSeries ℤ) (hA : A = 1 + X * A ^ 3 + X ^ 2 * A ^ 4) :
    (∀ n, coeff n A ≠ 0) ∧
    (∀ n : ℕ, (coeff (2*n+1) A).natAbs.factorization 2 = (catalan (2*n+1)).factorization 2 ∧
      (coeff (2*n+1) A).natAbs.factorization 2 = (catalan n).factorization 2) ∧
    (∀ n : ℕ, 2 ≤ n → (coeff (2*n) A).natAbs.factorization 2 =
      3 + (catalan (n-2)).factorization 2) :=
  ⟨GovernedDiscovery.A186997.source_coeff_ne_zero A hA,
   GovernedDiscovery.A186997.odd_index_bala A hA,
   GovernedDiscovery.A186997.even_index_bala A hA⟩

/-- The source equation has exactly one integral solution. -/
theorem existsUnique_source : ∃! A : PowerSeries ℤ, A = 1 + X * A ^ 3 + X ^ 2 * A ^ 4 :=
  ⟨GovernedDiscovery.A186997.series, GovernedDiscovery.A186997.series_eq,
    GovernedDiscovery.A186997.series_unique⟩

#print axioms bala
#print axioms existsUnique_source
end A186997
