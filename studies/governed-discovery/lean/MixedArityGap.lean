import PrimePowerGap

/-! The first positive, nonconstant binomial coefficient surviving a prime-power
modulus, for arbitrary arity rather than only prime-power arities. -/
namespace GovernedDiscovery
open PowerSeries GeneralizedParity

/-- At every 1≤j≤p^r, the binomial-row valuation is r−v_p(j) for d=p^r s,
p not dividing s. -/
theorem binomial_initial_valuation (p r s j : ℕ) (hp : p.Prime) (hs : ¬p ∣ s)
    (hj : 0 < j) (hjle : j ≤ p^r) :
    ((p^r*s).choose j).factorization p + j.factorization p = r := by
  let : Fact p.Prime := ⟨hp⟩
  let d := p^r*s
  have hs0 : s ≠ 0 := fun z => hs (z ▸ dvd_zero p)
  have hd : 0 < d := Nat.mul_pos (pow_pos hp.pos r) (by omega)
  have bound : p^r ≤ d := Nat.le_mul_of_pos_right _ (by omega)
  have low (i : ℕ) (hi : 0 < i) (hle : i < p^r) : (d.choose i : ZMod p) = 0 := by
    rw [← coeff_one_plus_X_pow]
    dsimp [d]
    rw [Nat.mul_comm, pow_mul, primePower_coeff p r, if_neg]
    exact fun dvd => (Nat.not_le_of_lt hle) (Nat.le_of_dvd hi dvd)
  have nonzero (k : ℕ) (hk : k < p^r) : ((d-1).choose k : ZMod p) ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have row := low (k+1) (by omega) hk
      have pascal : d.choose (k+1) = (d-1).choose k + (d-1).choose (k+1) := by
        nth_rw 1 [show d = (d-1)+1 by omega]
        exact Nat.choose_succ_succ _ _
      rw [pascal, Nat.cast_add] at row
      intro z
      rw [z, add_zero] at row
      exact ih (by omega) row
  have pred : ((d-1).choose (j-1)).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dvd
    exact nonzero (j-1) (by omega) ((CharP.cast_eq_zero_iff (ZMod p) p _).2 dvd)
  have product : d * (d-1).choose (j-1) = d.choose j * j := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.sub_add_cancel (by omega : 1 ≤ j)]
      using Nat.add_one_mul_choose_eq (d-1) (j-1)
  have val := congrArg (fun z : ℕ => z.factorization p) product
  rw [Nat.factorization_mul hd.ne' (Nat.choose_pos (by omega : j-1 ≤ d-1)).ne',
    Nat.factorization_mul (Nat.choose_pos (by omega : j ≤ d)).ne' hj.ne',
    Finsupp.add_apply, Finsupp.add_apply, pred, add_zero] at val
  have dval : d.factorization p = r := by
    simp only [d, Nat.factorization_mul (pow_pos hp.pos r).ne' hs0, Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hs, add_zero]
  exact val.symm.trans dval

/-- For every arity p^r*s with p∤s, the first surviving term after degree one is
at 1+p^max(0,r+1−a) modulo p^a. Its explicit residue and valuation are sharp. -/
theorem mixed_first_after_one (p r s a : ℕ) (hp : p.Prime) (hs : ¬p ∣ s) (ha : 0 < a)
    (B : PowerSeries (ZMod (p^a))) (eqn : B = 1 + X * B^(p^r*s)) :
    let t := r+1-a
    let j := p^t
    (∀ i, 1 ≤ i → i < j → coeff (i+1) B = 0) ∧
      coeff (j+1) B = ((p^r*s).choose j : ZMod (p^a)) ∧
      coeff (j+1) B ≠ 0 ∧
      ((p^r*s).choose j).factorization p = min r (a-1) := by
  let t := r+1-a
  let j := p^t
  have ht : t ≤ r := by dsimp [t]; omega
  have hj : j ≤ p^r := Nat.pow_le_pow_right hp.pos ht
  have hjpos : 0 < j := pow_pos hp.pos _
  have hs0 : s ≠ 0 := fun z => hs (z ▸ dvd_zero p)
  have hd : p^r ≤ p^r*s := Nat.le_mul_of_pos_right _ (by omega)
  have bins (i : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      ((p^r*s).choose i : ZMod (p^a)) = 0 := by
    apply (CharP.cast_eq_zero_iff (ZMod (p^a)) (p^a) _).mpr
    apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega : i ≤ p^r*s)).ne').mpr
    have val := binomial_initial_valuation p r s i hp hs hi (by omega)
    have small : i.factorization p < t := by
      by_contra! le
      have dv := (hp.pow_dvd_iff_le_factorization (by omega : i ≠ 0)).mpr le
      exact (Nat.not_le_of_lt hij) (Nat.le_of_dvd (by omega : 0 < i) dv)
    dsimp [t] at small
    omega
  have vanish (i : ℕ) (hi : 1 ≤ i) (hij : i < j) : coeff (i+1) B = 0 :=
    (prefix_iff_binomial (p^r*s) (j-1) B eqn).mpr
      (fun k hk hkj => bins k hk (by omega)) i hi (by omega)
  have atj : coeff (j+1) B = ((p^r*s).choose j : ZMod (p^a)) := by
    apply gap_successor _ _ B eqn
    intro i hi hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact vanish k (by omega) (by omega)
  have v := binomial_initial_valuation p r s j hp hs hjpos hj
  have vj : j.factorization p = t := Nat.factorization_pow_self hp
  dsimp [t] at vj
  have val : ((p^r*s).choose j).factorization p = min r (a-1) := by omega
  refine ⟨vanish, atj, ?_, val⟩
  rw [atj, ne_eq, CharP.cast_eq_zero_iff (ZMod (p^a)) (p^a),
    hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega : j ≤ p^r*s)).ne', val]
  omega

#print axioms binomial_initial_valuation
#print axioms mixed_first_after_one
end GovernedDiscovery
