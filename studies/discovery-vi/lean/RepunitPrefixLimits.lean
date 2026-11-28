import PrimeRepunitRigidity

/-! No uniform finite coefficient prefix detects binary-repunit support when
the degree of a polynomial driver is unrestricted. -/

namespace GovernedDiscovery.RepunitPrefixLimits
open PowerSeries GeneralizedParity PolynomialRigidity PrimeRepunitRigidity SparseTail

noncomputable def baseDriver : Polynomial (ZMod 2) := 1+Polynomial.X^2

noncomputable def perturbedDriver (N : ℕ) : Polynomial (ZMod 2) :=
  baseDriver+Polynomial.X^(2*N+3)

theorem base_support (n : ℕ) :
    coeff n (solution baseDriver) ≠ 0 ↔ ∃ k, n=repunitIndex 2 (k+1) := by
  have h : solution baseDriver=X*(C (1 : ZMod 2)+C (1 : ZMod 2)*(solution baseDriver)^(2^1)) :=
    by simpa [baseDriver] using solution_equation baseDriver
  obtain ⟨a,b⟩ := binomial_amplitudes 2 1 (by decide) 1 1 _ h
  simp only [pow_one] at a b
  refine ⟨b n,?_⟩
  rintro ⟨k,rfl⟩
  simp [a]

/-- A coefficient at the even index 2N+4 is the first difference between
the two solutions, as witnessed by their actual values zero and one. -/
theorem first_off_repunit (N : ℕ) :
    (∀ n ≤ 2*N+3, coeff n (solution (perturbedDriver N))=coeff n (solution baseDriver)) ∧
    coeff (2*N+4) (solution baseDriver)=0 ∧ coeff (2*N+4) (solution (perturbedDriver N))=1 := by
  let j:=2*N+3
  have small (i : ℕ) (hi : i<j) :
      (perturbedDriver N).coeff i=baseDriver.coeff i := by
    simp [perturbedDriver, Polynomial.coeff_X_pow, show i≠2*N+3 by omega]
  obtain ⟨before,difference⟩ := first_difference_general
    (solution_equation (perturbedDriver N)) (solution_equation baseDriver) j small
  have zero : coeff (2*N+4) (solution baseDriver)=0 := by
    by_contra nz
    obtain ⟨k,hk⟩ := (base_support _).mp nz
    simp only [repunitIndex] at hk
    omega
  have atj : (perturbedDriver N).coeff j=baseDriver.coeff j+1 := by
    simp [perturbedDriver,j,Polynomial.coeff_X_pow]
  have constant : baseDriver.coeff 0=1 := by simp [baseDriver,Polynomial.coeff_X_pow]
  rw [constant,one_pow,one_mul,atj] at difference
  change coeff (2*N+4) (solution (perturbedDriver N)) - coeff (2*N+4) (solution baseDriver)=_ at difference
  rw [zero,sub_zero] at difference
  exact ⟨before,zero,by simpa using difference⟩

/-- Every prescribed prefix has a pair of actual polynomial-driver solutions
which agree there and for which binary-repunit thinness has opposite truth values. -/
theorem no_uniform_prefix (N : ℕ) : ∃ P Q : Polynomial (ZMod 2),
    (∀ n ≤ N, coeff n (solution P)=coeff n (solution Q)) ∧
    Thin 2 (solution P) ∧ ¬ Thin 2 (solution Q) := by
  obtain ⟨before,_,after⟩ := first_off_repunit N
  refine ⟨baseDriver,perturbedDriver N,fun n hn => (before n (by omega)).symm,
    fun n => (base_support n).mp,?_⟩
  intro thin
  have nz : coeff (2*N+4) (solution (perturbedDriver N))≠0 := by rw [after]; decide
  obtain ⟨k,h⟩ := thin _ nz
  simp only [repunitIndex] at h
  omega

#print axioms base_support
#print axioms first_off_repunit
#print axioms no_uniform_prefix
end GovernedDiscovery.RepunitPrefixLimits
