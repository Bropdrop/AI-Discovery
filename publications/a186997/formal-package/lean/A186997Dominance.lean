import Mathlib.Data.Nat.Choose.Factorization

/-!
# A single minimally divisible term determines a finite difference

The arithmetic for the A186997 coefficients supplies the hypotheses.
The argument works for negative integers and either sign of the leading
term; here the difference subtracts the leading term and the remainder.
-/

namespace GovernedDiscovery.A186997

/-- Adding or subtracting terms divisible by the next power of two
does not change the exact exponent of two of the leading term. -/
theorem exact_two_adic_dominance {ι : Type*} (v : Nat) (U L : Int)
    (S : Finset ι) (f : ι → Int)
    (hU : (2:Int)^(v+1) ∣ U)
    (hL : (2:Int)^v ∣ L) (hL' : ¬(2:Int)^(v+1) ∣ L)
    (hf : ∀ k ∈ S, (2:Int)^(v+1) ∣ f k) :
    (2:Int)^v ∣ (U-(L+∑ k ∈ S, f k)) ∧
    ¬(2:Int)^(v+1) ∣ (U-(L+∑ k ∈ S, f k)) := by
  have step : (2:Int)^v ∣ (2:Int)^(v+1) := pow_dvd_pow 2 (by omega)
  have ht := Finset.dvd_sum hf
  refine ⟨dvd_sub (dvd_trans step hU) (dvd_add hL (dvd_trans step ht)),?_⟩
  intro hbad
  apply hL'
  have hd := dvd_sub (dvd_sub hU ht) hbad
  rwa [show (U - ∑ k ∈ S, f k) - (U-(L+∑ k ∈ S, f k)) = L by omega] at hd

/-- Identification with Mathlib's valuation of the absolute value.
The two divisibility tests automatically exclude zero. -/
theorem exact_dvd_valuation (v : Nat) (z : Int) (h : (2:Int)^v ∣ z)
    (hn : ¬(2:Int)^(v+1) ∣ z) : z.natAbs.factorization 2 = v := by
  have nz : z.natAbs ≠ 0 := by
    intro hz
    apply hn
    rw [Int.natAbs_eq_zero.mp hz]
    exact dvd_zero _
  have hpow (k : Nat) : (2:Int)^k ∣ z ↔ k ≤ z.natAbs.factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization nz,← Int.natCast_dvd]
    simp
  have hlo := (hpow v).mp h
  have hhi : ¬v+1 ≤ z.natAbs.factorization 2 := fun hc => hn ((hpow (v+1)).mpr hc)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hhi)) hlo

theorem finite_difference_valuation {ι : Type*} (v : Nat) (U L : Int)
    (S : Finset ι) (f : ι → Int) (hU : (2:Int)^(v+1) ∣ U)
    (hL : (2:Int)^v ∣ L) (hL' : ¬(2:Int)^(v+1) ∣ L)
    (hf : ∀ k ∈ S, (2:Int)^(v+1) ∣ f k) :
    (U-(L+∑ k ∈ S, f k)).natAbs.factorization 2 = v := by
  obtain ⟨h,hn⟩ := exact_two_adic_dominance v U L S f hU hL hL' hf
  exact exact_dvd_valuation v _ h hn

/-- Range version where the term at zero is the leading term and the
remaining indices run from one through h, inclusively. -/
theorem range_difference_valuation (v h : Nat) (U : Int) (f : Nat → Int)
    (hU : (2:Int)^(v+1) ∣ U)
    (hL : (2:Int)^v ∣ f 0) (hL' : ¬(2:Int)^(v+1) ∣ f 0)
    (hf : ∀ k, 1 ≤ k → k ≤ h → (2:Int)^(v+1) ∣ f k) :
    (U-∑ k ∈ Finset.range (h+1), f k).natAbs.factorization 2 = v := by
  rw [Finset.sum_range_succ',add_comm]
  apply finite_difference_valuation v U (f 0) (Finset.range h) (fun k=>f (k+1)) hU hL hL'
  intro k hk
  have := Finset.mem_range.mp hk
  exact hf (k+1) (by omega) (by omega)

#print axioms exact_two_adic_dominance
#print axioms exact_dvd_valuation
#print axioms finite_difference_valuation
#print axioms range_difference_valuation

end GovernedDiscovery.A186997
