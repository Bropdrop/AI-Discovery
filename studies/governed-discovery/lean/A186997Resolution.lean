import A186997Arithmetic
import A186997Dominance
import A186997LogDerivative
import A186997Series

/-!
The two 2-adic valuations conjectured by Peter Bala in 2016 for Paul D. Hanna's
OEIS A186997. The conclusions below quantify over every integer power series
satisfying the defining equation A = 1 + X A³ + X² A⁴.
-/

namespace GovernedDiscovery.A186997
open PowerSeries GovernedDiscovery.Hanna

private noncomputable def term (N k : ℕ) : ℤ :=
  (catalan (k-1):ℤ)*coeff N (u^(2*k))

private theorem term_shift (k j : ℕ) :
    term (2*k+j) k = (catalan (k-1):ℤ)*(2:ℤ)^j*coeff j (H^(2*k)) := by
  rw [term,coeff_u_pow,mul_assoc]

/-- Isolate the final Catalan summand k=h and apply divisibility to its complement. -/
private theorem valuation_at_top (N h v : ℕ) (hh : 0<h) (half : N/2=h)
    (uHigh : (2:ℤ)^(v+1) ∣ coeff N u)
    (lead : (2:ℤ)^v ∣ term N h ∧ ¬(2:ℤ)^(v+1) ∣ term N h)
    (tail : ∀ k, 0<k → k<h → (2:ℤ)^(v+1) ∣ term N k) :
    coeff N (X*series)≠0 ∧ v₂ (coeff N (X*series)).natAbs = v := by
  rw [coeff_decomposition,half]
  let S := Finset.Icc 1 h
  have mem : h∈S := Finset.mem_Icc.mpr ⟨hh,le_rfl⟩
  change (coeff N u-∑ k ∈ S, term N k)≠0 ∧ v₂ (coeff N u-∑ k ∈ S, term N k).natAbs=v
  rw [← Finset.add_sum_erase S (term N) mem]
  have high (k) (hk : k∈S.erase h) : (2:ℤ)^(v+1) ∣ term N k := by
    obtain ⟨ne, inside⟩ := Finset.mem_erase.mp hk
    have bounds := Finset.mem_Icc.mp inside
    exact tail k bounds.1 (by omega)
  obtain ⟨divides,exactOrder⟩ := exact_two_adic_dominance v (coeff N u)
    (term N h) (S.erase h) (term N) uHigh lead.1 lead.2 high
  exact ⟨fun zero => exactOrder (zero ▸ dvd_zero _), exact_dvd_valuation _ _ divides exactOrder⟩

/-- The even-degree coefficient of X A has the terminal term C_(h−1). -/
theorem even_degree_exact (h : ℕ) (hh : 0<h) :
    coeff (2*h) (X*series)≠0 ∧ v₂ (coeff (2*h) (X*series)).natAbs=ones h-1 := by
  apply valuation_at_top (2*h) h (ones h-1) hh (by omega)
  · rw [coeff_u _ (by omega)]
    exact even_u_high h hh
  · have top : term (2*h) h=(catalan (h-1):ℤ) := by
      simpa [H_pow_coeff_zero] using term_shift h 0
    rw [top]
    exact even_leading h hh
  · intro k hk kh
    let l := h-k
    have hl : 0<l := by dsimp [l]; omega
    have add : k+l=h := by dsimp [l]; omega
    have pos : 0<2*l := by omega
    have tail := even_degree_tail k l hk hl _
      (exponent_dvd_weighted_coeff H (2*k) (2*l) pos)
    have c := cat_val (h-1)
    rw [Nat.sub_add_cancel (by omega : 1≤h)] at c
    rw [show (ones h-1)+1=ones h by omega,show 2*h=2*k+2*l by omega,term_shift]
    simpa only [add] using tail

/-- The odd-degree coefficient of X A has terminal term 4h C_(h−1). -/
theorem odd_degree_exact (h : ℕ) (hh : 0<h) :
    coeff (2*h+1) (X*series)≠0 ∧ v₂ (coeff (2*h+1) (X*series)).natAbs=2+ones (h-1) := by
  apply valuation_at_top (2*h+1) h (2+ones (h-1)) hh (by omega)
  · rw [coeff_u _ (by omega),Nat.add_sub_cancel]
    exact odd_u_high h hh
  · have top : term (2*h+1) h=(catalan (h-1):ℤ)*4*h := by
      rw [term_shift,H_pow_coeff_one]
      push_cast
      ring
    rw [top]
    exact odd_leading h hh
  · intro k hk kh
    let l := h-k
    have hl : 0<l := by dsimp [l]; omega
    have add : k+l=h := by dsimp [l]; omega
    have tail := odd_degree_tail k l hk hl _
      (exponent_dvd_weighted_coeff H (2*k) (2*l+1) (by omega))
    rw [show 2*h+1=2*k+(2*l+1) by omega,term_shift]
    simpa only [add,show 2+ones (h-1)+1=3+ones (h-1) by omega] using tail

theorem even_degree_valuation (h : ℕ) (hh : 0<h) :
    v₂ (coeff (2*h) (X*series)).natAbs=ones h-1 := (even_degree_exact h hh).2

theorem odd_degree_valuation (h : ℕ) (hh : 0<h) :
    v₂ (coeff (2*h+1) (X*series)).natAbs=2+ones (h-1) := (odd_degree_exact h hh).2

/-- Every source coefficient is nonzero, including those whose totalized
factorization exponent equals zero. -/
theorem source_coeff_ne_zero (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4)
    (n : ℕ) : coeff n A≠0 := by
  by_cases z : n=0
  · subst n
    have eq := congrArg (coeff 0) source
    have : coeff 0 A=1 := by simpa [coeff_zero_eq_constantCoeff_apply] using eq
    rw [this]; decide
  rw [series_unique A source]
  by_cases even : n%2=0
  · have h := (odd_degree_exact (n/2) (by omega)).1
    rwa [coeff_succ_X_mul,show 2*(n/2)=n by omega] at h
  · have h := (even_degree_exact (n/2+1) (by omega)).1
    rwa [show 2*(n/2+1)=n+1 by omega,coeff_succ_X_mul] at h

/-- Both forms of Bala's odd-index formula, including n=0. -/
theorem odd_index_bala (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4) (n : ℕ) :
    v₂ (coeff (2*n+1) A).natAbs=v₂ (catalan (2*n+1)) ∧
      v₂ (coeff (2*n+1) A).natAbs=v₂ (catalan n) := by
  rw [series_unique A source]
  have e := even_degree_valuation (n+1) (by omega)
  rw [show 2*(n+1)=(2*n+1)+1 by omega,coeff_succ_X_mul] at e
  have cat1 := cat_val n
  have cat2 := cat_val (2*n+1)
  rw [show 2*n+1+1=2*(n+1) by omega,ones_double] at cat2
  omega

/-- Bala's even-index formula is asserted from n=2 onward. -/
theorem even_index_bala (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4)
    (n : ℕ) (hn : 2≤n) : v₂ (coeff (2*n) A).natAbs=3+v₂ (catalan (n-2)) := by
  rw [series_unique A source]
  have e := odd_degree_valuation n (by omega)
  rw [coeff_succ_X_mul] at e
  have cat := cat_val (n-2)
  rw [show n-2+1=n-1 by omega] at cat
  omega

/-- The unrestricted solution exists uniquely, and both exact orders hold. -/
theorem bala_resolution :
    ∃! A : PowerSeries ℤ, (A=1+X*A^3+X^2*A^4) ∧ (∀ n, coeff n A≠0) ∧
      (∀ n : ℕ, v₂ (coeff (2*n+1) A).natAbs=v₂ (catalan (2*n+1)) ∧
        v₂ (coeff (2*n+1) A).natAbs=v₂ (catalan n)) ∧
      (∀ n : ℕ, 2≤n → v₂ (coeff (2*n) A).natAbs=3+v₂ (catalan (n-2))) :=
  ⟨series,⟨series_eq,source_coeff_ne_zero series series_eq,odd_index_bala series series_eq,even_index_bala series series_eq⟩,
    fun A h => series_unique A h.1⟩

#print axioms source_coeff_ne_zero
#print axioms odd_index_bala
#print axioms even_index_bala
#print axioms bala_resolution
end GovernedDiscovery.A186997
