import PrimeRepunitRigidity

/-! A single implicit equation over Z/6 has support the union of positive
binary and ternary repunits. Both source reductions have an exact repunit coefficient formula. -/

namespace GovernedDiscovery.MixedRepunitSupport
open PowerSeries GeneralizedParity PolynomialRigidity PrimeRepunitRigidity

noncomputable def driver : Polynomial (ZMod 6) :=
  1 + 3 * Polynomial.X^2 + 4 * Polynomial.X^3

private abbrev red2 := ZMod.castHom (by decide : 2∣6) (ZMod 2)
private abbrev red3 := ZMod.castHom (by decide : 3∣6) (ZMod 3)

private theorem detected (x : ZMod 6) : x≠0 ↔ red2 x≠0 ∨ red3 x≠0 := by
  revert x
  decide

private theorem unit_binomial (p : ℕ) [Fact p.Prime] (hp : 1<p)
    (S : PowerSeries (ZMod p)) (h : S=X*(1+S^p)) :
    ∀ n, coeff n S≠0 ↔ ∃ k, n=repunitIndex p (k+1) := by
  have hs : S = X*(C (1 : ZMod p)+C (1 : ZMod p)*S^(p^1)) := by simpa using h
  obtain ⟨a,b⟩ := binomial_amplitudes p 1 (by simpa using hp) 1 1 S hs
  simp only [pow_one] at a b
  intro n
  refine ⟨b n,?_⟩
  rintro ⟨k,rfl⟩
  simp [a]

/-- CRT detects the union of the two supports for every solution. -/
theorem union_support (S : PowerSeries (ZMod 6)) (hS : S=X*driver.eval₂ C S) (n : ℕ) :
    coeff n S≠0 ↔ (∃ k, n=repunitIndex 2 (k+1)) ∨ (∃ k, n=repunitIndex 3 (k+1)) := by
  have he : S=X*(1+3*S^2+4*S^3) := by simpa [driver] using hS
  have h2 : map red2 S=X*(1+(map red2 S)^2) := by
    have h := congrArg (map red2) he
    simpa only [map_mul,map_X,map_add,map_pow,map_one,map_ofNat,
      show (3:PowerSeries (ZMod 2))=1 by simpa only [map_ofNat, map_zero, map_one] using congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2)) (by decide : (3:ZMod 2)=1),
      show (4:PowerSeries (ZMod 2))=0 by simpa only [map_ofNat, map_zero, map_one] using congrArg (C : ZMod 2 →+* PowerSeries (ZMod 2)) (by decide : (4:ZMod 2)=0),one_mul,zero_mul,add_zero] using h
  have h3 : map red3 S=X*(1+(map red3 S)^3) := by
    have h := congrArg (map red3) he
    simpa only [map_mul,map_X,map_add,map_pow,map_one,map_ofNat,
      show (3:PowerSeries (ZMod 3))=0 by simpa only [map_ofNat, map_zero, map_one] using congrArg (C : ZMod 3 →+* PowerSeries (ZMod 3)) (by decide : (3:ZMod 3)=0),
      show (4:PowerSeries (ZMod 3))=1 by simpa only [map_ofNat, map_zero, map_one] using congrArg (C : ZMod 3 →+* PowerSeries (ZMod 3)) (by decide : (4:ZMod 3)=1),one_mul,zero_mul,add_zero] using h
  rw [detected, ← coeff_map red2, ← coeff_map red3,
    unit_binomial 2 (by decide) _ h2, unit_binomial 3 (by decide) _ h3]

/-- The coefficientwise successive-substitution solution supplies the source. -/
theorem exists_unique_source : ∃! S : PowerSeries (ZMod 6), S=X*driver.eval₂ C S :=
  existsUnique_pointed driver

theorem solution_support (n : ℕ) :
    coeff n (solution driver)≠0 ↔
      (∃ k, n=repunitIndex 2 (k+1)) ∨ (∃ k, n=repunitIndex 3 (k+1)) :=
  union_support _ (solution_equation _) n

#print axioms exists_unique_source
#print axioms union_support
#print axioms solution_support
end GovernedDiscovery.MixedRepunitSupport
