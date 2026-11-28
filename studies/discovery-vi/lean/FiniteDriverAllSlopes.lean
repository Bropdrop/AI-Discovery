import FiniteDriverModular
import NonunitPolynomialSupport

/-! Finite-support decision for every polynomial driver, with arbitrary
zero-divisor slope, over an arbitrary nonzero finite residue ring. -/
namespace GovernedDiscovery.FiniteDriver
open PowerSeries PolynomialRigidity

private theorem map_equation {R D : Type*} [CommRing R] [CommRing D] (f : R →+* D)
    (Q : Polynomial R) (T : PowerSeries R) (src : T=X*Q.eval₂ C T) :
    map f T=X*(Q.map f).eval₂ C (map f T) := by
  have e:=congrArg (map f) src
  rw [map_mul,map_X,Polynomial.hom_eval₂] at e
  rw [Polynomial.eval₂_map]
  have hc : (map f).comp C=C.comp f := RingHom.ext fun t => map_C f t
  rwa [hc] at e

/-- The j+1 coefficient is weighted by c^j in the reduction modulo
q=m/gcd(m,c). The test is vacuous for q=1, when S is identically zero. -/
theorem finite_iff_all_slopes (m c : ℕ) (hm : 0<m) (P : Polynomial (ZMod m))
    (hc : P.coeff 0=(c : ZMod m)) (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    IsPolynomialSeries S ↔ ∀ p∈(m/m.gcd c).primeFactors, ∀ j : ℕ,
      p∣(P.coeff (j+1)).val*c^j := by
  let : NeZero m:=⟨hm.ne'⟩
  let q:=m/m.gcd c
  have qp : 0<q := Nat.div_gcd_pos_of_pos_left c hm
  let f:=ZMod.castHom (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m c) : q∣m) (ZMod q)
  let Q:=NonunitPolynomial.normalized (c : ZMod m) P
  let T:=solution Q
  have rz (v : ZMod m) : f v=0 ↔ (c : ZMod m)*v=0 := by
    obtain ⟨z,rfl⟩:=ZMod.natCast_zmod_surjective v
    rw [map_natCast,←Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff,
      NonunitBinomial.cancel_slope m c z hm]
  have eq : S=C (c : ZMod m)*T:=NonunitPolynomial.factor_solution (c : ZMod m) P hc S src
  have transfer : IsPolynomialSeries S ↔ IsPolynomialSeries (map f T) := by
    rw [polynomial_iff_eventually_zero,polynomial_iff_eventually_zero]
    simp only [eq,coeff_C_mul,coeff_map,rz]
  have hQ : (Q.map f).coeff 0=1 := by simp [Q,Polynomial.coeff_map]
  have unit : IsUnit ((Q.map f).coeff 0) := hQ ▸ isUnit_one
  rw [transfer,unit_finite_iff qp (Q.map f) unit (map f T) (map_equation f Q T (solution_equation Q))]
  have test (p : ℕ) (hp : p∈q.primeFactors) (j : ℕ) :
      p∣((Q.map f).coeff (j+1)).val ↔ p∣(P.coeff (j+1)).val*c^j := by
    have pd:=Nat.dvd_of_mem_primeFactors hp
    rw [←reduction_val qp pd]
    have val:=congrArg f (ZMod.natCast_zmod_val (P.coeff (j+1)))
    rw [map_natCast] at val
    have ce : (Q.map f).coeff (j+1)=(((P.coeff (j+1)).val*c^j : ℕ):ZMod q) := by
      rw [Polynomial.coeff_map,NonunitPolynomial.normalized_succ,map_mul,map_pow,map_natCast,
        Nat.cast_mul,Nat.cast_pow,val]
    rw [ce,map_natCast,ZMod.natCast_eq_zero_iff]
  constructor
  · intro h p hp j
    exact (test p hp j).mp (h p hp (j+1) (by omega))
  · intro h p hp j hj
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (test p hp k).mpr (h p hp k)

/-- A finite list suffices: only positive degrees in the support of P matter. -/
theorem finite_iff_bounded_test (m c : ℕ) (hm : 0<m) (P : Polynomial (ZMod m))
    (hc : P.coeff 0=(c : ZMod m)) (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    IsPolynomialSeries S ↔ ∀ p∈(m/m.gcd c).primeFactors, ∀ j<P.natDegree,
      p∣(P.coeff (j+1)).val*c^j := by
  rw [finite_iff_all_slopes m c hm P hc S src]
  constructor
  · exact fun h p hp j _ => h p hp j
  · intro h p hp j
    by_cases small : j<P.natDegree
    · exact h p hp j small
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j+1),
        ZMod.val_zero,zero_mul]
      exact dvd_zero _

#print axioms finite_iff_all_slopes
#print axioms finite_iff_bounded_test
end GovernedDiscovery.FiniteDriver
