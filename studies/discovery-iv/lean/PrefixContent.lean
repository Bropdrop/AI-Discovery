import MixedArityGap

/-! Common divisors of initial Fuss–Catalan coefficients. -/
namespace GovernedDiscovery.PrefixContent

open PowerSeries

/-- The integer gcd of the coefficients at indices 2 through N+1. -/
noncomputable def prefixGcd (A : PowerSeries ℕ) (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).gcd (fun j => coeff (j+1) A)

theorem pow_dvd_prefix_iff (p r s a N : ℕ) (hp : p.Prime) (hs : ¬ p ∣ s) (ha : 0 < a)
    (A : PowerSeries ℕ) (source : A = 1 + X * A^(p^r*s)) :
    p^a ∣ prefixGcd A N ↔ N < p^(r+1-a) := by
  let B := PowerSeries.map (Nat.castRingHom (ZMod (p^a))) A
  have hB : B = 1 + X * B^(p^r*s) := by
    simpa [B] using congrArg (PowerSeries.map (Nat.castRingHom (ZMod (p^a)))) source
  have h := mixed_first_after_one p r s a hp hs ha B hB
  have cv (i : ℕ) : coeff i B = 0 ↔ p^a ∣ coeff i A := by
    simpa [B, PowerSeries.coeff_map] using
      (CharP.cast_eq_zero_iff (ZMod (p^a)) (p^a) (coeff i A))
  rw [prefixGcd, Finset.dvd_gcd_iff]
  constructor
  · intro hdiv
    by_contra! bound
    have hi : p^(r+1-a) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨pow_pos hp.pos _, bound⟩
    exact h.2.2.1 ((cv _).mpr (hdiv _ hi))
  · intro bound i hi
    have mem := Finset.mem_Icc.mp hi
    exact (cv _).mp (h.1 i mem.1 (lt_of_le_of_lt mem.2 bound))

/-- All prime-power divisors of the prefix, including exponent zero.
The number on the right is the exact p-adic order when N is positive. -/
theorem prefix_exponent_iff (p r s a N : ℕ) (hp : p.Prime) (hs : ¬ p ∣ s)
    (hN : 0 < N) (A : PowerSeries ℕ) (source : A = 1 + X * A^(p^r*s)) :
    p^a ∣ prefixGcd A N ↔ a ≤ r - Nat.log p N := by
  by_cases ha : a = 0
  · simp [ha]
  rw [pow_dvd_prefix_iff p r s a N hp hs (by omega) A source,
    ← Nat.log_lt_iff_lt_pow hp.one_lt hN.ne']
  omega

theorem prefix_valuation (p r s N : ℕ) (hp : p.Prime) (hs : ¬ p ∣ s)
    (hN : 0 < N) (A : PowerSeries ℕ) (source : A = 1 + X * A^(p^r*s)) :
    prefixGcd A N ≠ 0 ∧ (prefixGcd A N).factorization p = r - Nat.log p N := by
  have test := fun a => prefix_exponent_iff p r s a N hp hs hN A source
  have nz : prefixGcd A N ≠ 0 := by
    intro h
    have absurd := (test (r+1)).mp (h ▸ dvd_zero _)
    omega
  refine ⟨nz, le_antisymm ?_ ?_⟩
  · exact (test _).mp ((hp.pow_dvd_iff_le_factorization nz).mpr le_rfl)
  · exact (hp.pow_dvd_iff_le_factorization nz).mp ((test _).mpr le_rfl)

/-- Least common multiple of the positive integers at most N. -/
def initialLcm : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (initialLcm n) (n+1)

private theorem initialLcm_ne_zero (n : ℕ) : initialLcm n ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.lcm_ne_zero ih (Nat.succ_ne_zero _)

private theorem entry_dvd_initialLcm (k n : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    k ∣ initialLcm n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n+1
    · subst k; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem initialLcm_valuation (p N : ℕ) (hp : p.Prime) (hN : 0 < N) :
    (initialLcm N).factorization p = Nat.log p N := by
  have upper (n : ℕ) (hn : n ≤ N) : (initialLcm n).factorization p ≤ Nat.log p N := by
    induction n with
    | zero => simp [initialLcm]
    | succ n ih =>
      rw [initialLcm, Nat.factorization_lcm (initialLcm_ne_zero _) (Nat.succ_ne_zero _)]
      change max _ _ ≤ _
      apply max_le (ih (by omega))
      apply Nat.le_log_of_pow_le hp.one_lt
      exact le_trans (Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd _ _)) hn
  refine le_antisymm (upper N le_rfl) ?_
  apply (hp.pow_dvd_iff_le_factorization (initialLcm_ne_zero N)).mp
  exact entry_dvd_initialLcm _ _ (pow_pos hp.pos _) (Nat.pow_log_le_self _ hN.ne')

/-- The complete prefix gcd, simultaneously at every prime. -/
theorem prefix_gcd_closed (d N : ℕ) (hd : 0 < d) (hN : 0 < N)
    (A : PowerSeries ℕ) (source : A = 1 + X * A^d) :
    prefixGcd A N = d / Nat.gcd d (initialLcm N) := by
  have test (p : ℕ) (hp : p.Prime) : prefixGcd A N ≠ 0 ∧
      (prefixGcd A N).factorization p = d.factorization p - Nat.log p N := by
    apply prefix_valuation p (d.factorization p) (d / p^(d.factorization p)) N hp
        (Nat.not_dvd_ordCompl hp hd.ne') hN
    simpa only [Nat.ordProj_mul_ordCompl_eq_self] using source
  have gd := Nat.gcd_dvd_left d (initialLcm N)
  have nz := (Nat.div_pos (Nat.le_of_dvd hd gd) (Nat.gcd_pos_of_pos_left _ hd)).ne'
  apply Nat.eq_of_factorization_eq (test 2 Nat.prime_two).1 nz
  intro p
  by_cases hp : p.Prime
  · rw [(test p hp).2, Nat.factorization_div gd,
      Nat.factorization_gcd hd.ne' (initialLcm_ne_zero _)]
    change _ = d.factorization p - min (d.factorization p) ((initialLcm N).factorization p)
    rw [initialLcm_valuation p N hp hN]
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

#print axioms initialLcm_valuation
#print axioms prefix_gcd_closed

#print axioms prefix_valuation
#print axioms pow_dvd_prefix_iff
#print axioms prefix_exponent_iff

end GovernedDiscovery.PrefixContent
