import CompositeSupport
import Mathlib.Data.Nat.Choose.Factorization

namespace GovernedDiscovery
open PowerSeries

/-- For arity p^r and modulus p^a, locate the first nonzero term after degree one.
The formula includes a=1, a>r and r=0. -/
theorem primePower_first_after_one (p r a : ℕ) (prime : p.Prime) (ha : 0 < a)
    (B : PowerSeries (ZMod (p^a))) (eqn : B = 1 + X * B^(p^r)) :
    let t := r+1-a
    let j := p^t
    (∀ i, 1 ≤ i → i < j → coeff (i+1) B = 0) ∧
      coeff (j+1) B = ((p^r).choose j : ZMod (p^a)) ∧
      coeff (j+1) B ≠ 0 ∧
      ((p^r).choose j).factorization p = min r (a-1) := by
  let t := r+1-a
  let j := p^t
  have ht : t ≤ r := by dsimp [t]; omega
  have hj : j ≤ p^r := Nat.pow_le_pow_right prime.pos ht
  have hjpos : 0 < j := pow_pos prime.pos _
  have bins (i : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      ((p^r).choose i : ZMod (p^a)) = 0 := by
    apply (CharP.cast_eq_zero_iff (ZMod (p^a)) (p^a) _).mpr
    have hi' : i ≤ p^r := by omega
    apply (prime.pow_dvd_iff_le_factorization (Nat.choose_pos hi').ne').mpr
    have val := Nat.factorization_choose_prime_pow_add_factorization prime hi' (by omega)
    have small : i.factorization p < t := by
      by_contra! le
      have dv := (prime.pow_dvd_iff_le_factorization (by omega : i ≠ 0)).mpr le
      have bound := Nat.le_of_dvd (by omega : 0 < i) dv
      exact (Nat.not_le_of_lt hij) bound
    dsimp [t] at small
    omega
  have vanish (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : coeff (i+1) B = 0 :=
    (prefix_iff_binomial (p^r) (j-1) B eqn).mpr
      (fun k hk hkj => bins k hk (by omega)) i hi (by omega)
  have atj : coeff (j+1) B = ((p^r).choose j : ZMod (p^a)) := by
    apply gap_successor _ _ B eqn
    intro i hi hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact vanish k (by omega) (by omega)
  have val : ((p^r).choose j).factorization p = min r (a-1) := by
    rw [Nat.factorization_choose_prime_pow prime hj hjpos.ne']
    dsimp [j]
    rw [Nat.factorization_pow_self prime]
    dsimp [t]; omega
  refine ⟨vanish, atj, ?_, val⟩
  rw [atj, ne_eq, CharP.cast_eq_zero_iff (ZMod (p^a)) (p^a),
    prime.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne', val]
  omega

#print axioms primePower_first_after_one
end GovernedDiscovery
