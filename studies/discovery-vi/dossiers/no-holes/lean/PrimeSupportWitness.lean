import FiniteDriverAllSlopes
import SparseRepunitTail

/-! An actual normalized prime-field source with unbounded support contained
in the support of the original composite-modulus source. No CRT choice is needed. -/
namespace GovernedDiscovery.PrimeSupportWitness
open PowerSeries SparseTail FiniteDriver PolynomialRigidity

theorem unbounded_iff_not_polynomial {R : Type*} [CommRing R] (S : PowerSeries R) :
    Unbounded S ↔ ¬IsPolynomialSeries S := by
  rw [polynomial_iff_eventually_zero]
  simp only [Unbounded,not_exists,not_forall,exists_prop]

private theorem map_equation {R D : Type*} [CommRing R] [CommRing D] (f : R →+* D)
    (Q : Polynomial R) (T : PowerSeries R) (src : T=X*Q.eval₂ C T) :
    map f T=X*(Q.map f).eval₂ C (map f T) := by
  have e:=congrArg (map f) src
  rw [map_mul,map_X,Polynomial.hom_eval₂] at e
  rw [Polynomial.eval₂_map]
  have hc : (map f).comp C=C.comp f := RingHom.ext fun t => map_C f t
  rwa [hc] at e

/-- Every unbounded composite source contains, coefficientwise on support,
an unbounded normalized prime-field source. The witness p divides the effective modulus. -/
theorem exists_prime_witness (m c : ℕ) (hm : 0<m) (P : Polynomial (ZMod m))
    (hc : P.coeff 0=(c : ZMod m)) (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S)
    (unb : Unbounded S) :
    ∃ p, p.Prime ∧ p∣m/m.gcd c ∧ ∃ B : Polynomial (ZMod p), ∃ U : PowerSeries (ZMod p),
      B.coeff 0=1 ∧ U=X*B.eval₂ C U ∧ Unbounded U ∧
      (∀ n, coeff n U≠0 → coeff n S≠0) ∧
      (∀ j, B.coeff (j+1)=(((P.coeff (j+1)).val*c^j : ℕ):ZMod p)) ∧
      ∀ n, ((coeff n S).val : ZMod p)=(c : ZMod p)*coeff n U := by
  classical
  let : NeZero m:=⟨hm.ne'⟩
  have no := (unbounded_iff_not_polynomial S).mp unb
  rw [finite_iff_all_slopes m c hm P hc S src] at no
  push Not at no
  obtain ⟨p,hp,j,fail⟩:=no
  have pr:=Nat.prime_of_mem_primeFactors hp
  have pq:=Nat.dvd_of_mem_primeFactors hp
  have pm:=dvd_trans pq (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m c))
  let : Fact p.Prime:=⟨pr⟩
  let f:=ZMod.castHom pm (ZMod p)
  let Q:=NonunitPolynomial.normalized (c : ZMod m) P
  let T:=solution Q
  let B:=Q.map f
  let U:=map f T
  have b0 : B.coeff 0=1 := by simp [B,Q,Polynomial.coeff_map]
  have us : U=X*B.eval₂ C U := map_equation f Q T (solution_equation Q)
  have shape (i : ℕ) : B.coeff (i+1)=(((P.coeff (i+1)).val*c^i : ℕ):ZMod p) := by
    have val:=congrArg f (ZMod.natCast_zmod_val (P.coeff (i+1)))
    rw [map_natCast] at val
    rw [show B=Q.map f by rfl,Polynomial.coeff_map,NonunitPolynomial.normalized_succ,map_mul,
      map_pow,map_natCast,Nat.cast_mul,Nat.cast_pow,val]
  have bj : B.coeff (j+1)≠0 := fun z => fail ((ZMod.natCast_eq_zero_iff ..).mp (shape j ▸ z))
  have ub : Unbounded U := by
    rw [unbounded_iff_not_polynomial]
    rintro ⟨D,ed⟩
    have ds:=polynomial_source B D (ed ▸ us)
    have deg:=domain_obstruction B D (by simp [b0]) ds
    exact bj (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have eq : S=C (c : ZMod m)*T:=NonunitPolynomial.factor_solution (c : ZMod m) P hc S src
  refine ⟨p,pr,pq,B,U,b0,us,ub,?_,shape,?_⟩
  · intro n nz zero
    rw [eq,coeff_C_mul] at zero
    have ez:=congrArg (fun x : ZMod m => (c : ZMod m)*x)
      (ZMod.natCast_zmod_val (coeff n T))
    change (c : ZMod m)*((coeff n T).val:ℕ)=(c : ZMod m)*coeff n T at ez
    rw [zero,←Nat.cast_mul,ZMod.natCast_eq_zero_iff,NonunitBinomial.cancel_slope m c _ hm] at ez
    apply nz
    exact (reduction_val hm pm (coeff n T)).mpr (dvd_trans pq ez)
  · intro n
    have val:=congrArg f (ZMod.natCast_zmod_val (coeff n S))
    rw [map_natCast] at val
    rw [val,eq,coeff_C_mul,map_mul,map_natCast]
    rfl

#print axioms exists_prime_witness
end GovernedDiscovery.PrimeSupportWitness
