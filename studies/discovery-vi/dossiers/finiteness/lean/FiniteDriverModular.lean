import FiniteDriverCore
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic

/-! A decidable finite-support criterion for unit-slope polynomial drivers modulo m. -/
namespace GovernedDiscovery.FiniteDriver
open PowerSeries

private theorem overlap (m n : ℕ) (h : ∀ p∈m.primeFactors, p∣n) :
    (∏ p∈m.primeFactors,p) ∣ n := by
  by_cases nz : n=0
  · simp [nz]
  have subset : m.primeFactors ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,h p hp,nz⟩
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ subset) (Nat.prod_primeFactors_dvd n)

theorem reduction_val {m p : ℕ} (hm : 0<m) (pf : p∣m) (x : ZMod m) :
    ZMod.castHom pf (ZMod p) x=0 ↔ p∣x.val := by
  let : NeZero m := ⟨hm.ne'⟩
  let f := ZMod.castHom pf (ZMod p)
  have c:=congrArg f (ZMod.natCast_zmod_val x)
  rw [map_natCast] at c
  change f x=0 ↔ _
  rw [←c,ZMod.natCast_eq_zero_iff]

private theorem finite_driver_factor {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m))
    (h : ∀ p∈m.primeFactors, ∀ j, 0<j → p∣(P.coeff j).val) :
    ∃ Q : Polynomial (ZMod m), P=Polynomial.C (P.coeff 0)+
      Polynomial.C ((∏ p∈m.primeFactors,p : ℕ) : ZMod m)*Q := by
  let : NeZero m := ⟨hm.ne'⟩
  let rad:=∏ p∈m.primeFactors,p
  have fac : Polynomial.C (rad : ZMod m) ∣ P-Polynomial.C (P.coeff 0) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.coeff_sub,Polynomial.coeff_C]
    by_cases z : j=0
    · simp [z]
    · rw [if_neg z,sub_zero]
      obtain ⟨k,eq⟩:=overlap m (P.coeff j).val (fun p hp => h p hp j (by omega))
      refine ⟨(k : ZMod m),?_⟩
      simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,rad] using congrArg (fun n : ℕ => (n : ZMod m)) eq
  obtain ⟨Q,q⟩:=fac
  exact ⟨Q,by rw [←q];ring⟩

/-- For every finite residue ring and every unit slope, the true series
has finite support precisely when each prime divisor of m divides every
nonconstant coefficient of its driver. -/
theorem unit_finite_iff {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m))
    (hu : IsUnit (P.coeff 0)) (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    IsPolynomialSeries S ↔ ∀ p∈m.primeFactors, ∀ j, 0<j → p∣(P.coeff j).val := by
  constructor
  · rintro ⟨Q,rfl⟩ p hp j hj
    have prim := Nat.prime_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨prim⟩
    have pf:=Nat.dvd_of_mem_primeFactors hp
    let f:=ZMod.castHom pf (ZMod p)
    have eq:=congrArg (Polynomial.map f) (polynomial_source P Q src)
    simp only [Polynomial.map_mul,Polynomial.map_comp,Polynomial.map_X] at eq
    have unit : IsUnit ((P.map f).coeff 0) := by rw [Polynomial.coeff_map];exact hu.map f
    have deg:=domain_obstruction (P.map f) (Q.map f) unit.ne_zero eq
    have coeff0:=Polynomial.coeff_eq_zero_of_natDegree_lt (p:=P.map f)
      (show (P.map f).natDegree<j by omega)
    rw [Polynomial.coeff_map] at coeff0
    exact (reduction_val hm pf _).mp coeff0
  · intro all
    obtain ⟨Q,shape⟩:=finite_driver_factor hm P all
    let rad:=∏ p∈m.primeFactors,p
    have nilp : ((rad:ℕ):ZMod m)^m=0 := by
      rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_prod_primeFactors_pow_self hm.ne'
    exact ⟨approx P m,finite_of_nilpotent_factor P Q (P.coeff 0) _ shape S src m nilp⟩

/-- Over a prime power the actual solution is already the a-th polynomial
Picard approximation whenever p divides the nonconstant coefficients. -/
theorem prime_power_approx {p a : ℕ} (hp : p.Prime) (ha : 0<a) (P : Polynomial (ZMod (p^a)))
    (S : PowerSeries (ZMod (p^a))) (src : S=X*P.eval₂ C S)
    (all : ∀ j, 0<j → p∣(P.coeff j).val) : S=(approx P a : PowerSeries (ZMod (p^a))) := by
  have hm : 0<p^a := pow_pos hp.pos _
  have primes : (p^a).primeFactors={p} := by rw [Nat.primeFactors_pow p ha.ne',hp.primeFactors]
  have all' : ∀ q∈(p^a).primeFactors, ∀ j, 0<j → q∣(P.coeff j).val := by simpa [primes] using all
  obtain ⟨Q,shape⟩:=finite_driver_factor hm P all'
  simp only [primes,Finset.prod_singleton] at shape
  apply finite_of_nilpotent_factor P Q (P.coeff 0) (p : ZMod (p^a)) shape S src a
  rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]

#print axioms unit_finite_iff
#print axioms prime_power_approx
end GovernedDiscovery.FiniteDriver
