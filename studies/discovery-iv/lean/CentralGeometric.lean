import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import HannaCoefficientValuation
import UniqueMinimumValuation
import WeightedPolynomial

namespace GovernedDiscovery.CentralGeometric
open Polynomial
open scoped Polynomial

abbrev ZPoly := ℤ[X]

/-- Homogeneous re-expression in the basis x^j(1+x)^(D-2j). -/
noncomputable def lift (D : ℕ) : ZPoly →+ ZPoly where
  toFun p := p.sum fun j c => C c * X^j * (1+X)^(D-2*j)
  map_zero' := by simp
  map_add' p q := by
    apply Polynomial.sum_add_index <;> intros <;> simp [add_mul]

@[simp] theorem lift_monomial (D j : ℕ) (c : ℤ) :
    lift D (monomial j c) = C c * X^j * (1+X)^(D-2*j) := by
  change (monomial j c).sum (fun i t => C t * (X : ZPoly)^i * (1+X)^(D-2*i)) = _
  rw [Polynomial.sum_monomial_index]; simp

@[simp] theorem lift_one (D : ℕ) : lift D 1 = (1+X)^D := by
  rw [← C_1, ← monomial_zero_left, lift_monomial]
  simp

theorem lift_mul (D E : ℕ) (a b : ZPoly)
    (ha : 2*a.natDegree ≤ D) (hb : 2*b.natDegree ≤ E) :
    lift (D+E) (a*b) = lift D a * lift E b := by
  have expand (p : ZPoly) : p = ∑ i ∈ p.support, monomial i (p.coeff i) :=
    (Polynomial.sum_monomial_eq p).symm
  conv_lhs => rw [expand a, expand b, Finset.sum_mul, map_sum]
  conv_rhs => rw [expand a, expand b, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have ai := le_natDegree_of_mem_supp i hi
  have bj := le_natDegree_of_mem_supp j hj
  rw [monomial_mul_monomial, lift_monomial, lift_monomial, lift_monomial, map_mul, pow_add,
    show D+E-2*(i+j)=(D-2*i)+(E-2*j) by omega, pow_add]
  ring

theorem lift_pow (D : ℕ) (a : ZPoly) (ha : 2*a.natDegree≤D) (m : ℕ) :
    lift (m*D) (a^m) = (lift D a)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, pow_succ, lift_mul, ih, pow_succ]
    · have h := natDegree_pow_le (p := a) (n := m)
      calc 2*(a^m).natDegree ≤ 2*(m*a.natDegree) := Nat.mul_le_mul_left _ h
           _ = m*(2*a.natDegree) := by ring
           _ ≤ m*D := Nat.mul_le_mul_left m ha
    · exact ha

/-- The gamma polynomial for the factor 1+x^(2^h). -/
noncomputable def binaryFactor : ℕ → ZPoly
  | 0 => 1
  | h+1 => (binaryFactor h)^2 - monomial (2^h) 2

theorem binary_bound (h : ℕ) : 2*(binaryFactor h).natDegree ≤ 2^h := by
  induction h with
  | zero => simp [binaryFactor]
  | succ h ih =>
    rw [binaryFactor, Nat.pow_succ]
    have p := natDegree_pow_le (p:=binaryFactor h) (n:=2)
    have m := natDegree_monomial_le (m:=2^h) (a:= (2:ℤ))
    have q := natDegree_sub_le ((binaryFactor h)^2) (monomial (2^h) 2)
    omega

theorem lift_binary (h : ℕ) : lift (2^h) (binaryFactor h) = 1+X^(2^h) := by
  induction h with
  | zero => simp [binaryFactor]
  | succ h ih =>
    rw [binaryFactor, map_sub, lift_monomial, Nat.pow_succ, Nat.mul_comm (2^h) 2,
      lift_pow _ _ (binary_bound h) 2, ih, Nat.sub_self, pow_zero, mul_one]
    rw [pow_mul]
    simp only [map_ofNat]
    ring

/-- Product of the gamma polynomials for 1+x, 1+x², ..., 1+x^(2^(r-1)). -/
noncomputable def geometricBasis : ℕ → ZPoly
  | 0 => 1
  | r+1 => geometricBasis r * binaryFactor r

theorem geometric_bound (r : ℕ) : 2*(geometricBasis r).natDegree ≤ 2^r-1 := by
  induction r with
  | zero => simp [geometricBasis]
  | succ r ih =>
    rw [geometricBasis, Nat.pow_succ]
    have h := binary_bound r
    have pos : 0 < 2^r := Nat.two_pow_pos _
    have q : (geometricBasis r * binaryFactor r).natDegree ≤ _ := natDegree_mul_le
    omega

/-- Geometric polynomial with exactly 2^r terms in its literal monomial basis. -/
noncomputable def geometric (r : ℕ) : ZPoly := ∑ i ∈ Finset.range (2^r), X^i

theorem geometric_succ (r : ℕ) : geometric (r+1)=geometric r*(1+X^(2^r)) := by
  unfold geometric
  rw [Nat.pow_succ, Nat.mul_two, Finset.sum_range_add, mul_add, mul_one,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← pow_add,Nat.add_comm]

theorem lift_geometric (r : ℕ) : lift (2^r-1) (geometricBasis r)=geometric r := by
  induction r with
  | zero => simp [geometricBasis,geometric]
  | succ r ih =>
    have pos := Nat.two_pow_pos r
    rw [geometricBasis, Nat.pow_succ, show 2^r*2-1=(2^r-1)+2^r by omega,
      lift_mul _ _ _ _ (geometric_bound r) (binary_bound r), ih, lift_binary,geometric_succ]

theorem central_formula (M : ℕ) (B : ZPoly) (hb : B.natDegree ≤ M) :
    (lift (2*M) B).coeff M =
      ∑ j ∈ Finset.range (M+1), B.coeff j * (((2*(M-j)).choose (M-j) : ℕ) : ℤ) := by
  change (B.sum (fun j c => C c * (X:ZPoly)^j * (1+X)^(2*M-2*j))).coeff M = _
  rw [B.sum_over_range' (fun n => by simp) (M+1) (by omega), finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j≤M := by simpa using Finset.mem_range.mp hj
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos h,
    show 2*M-2*j=2*(M-j) by omega, coeff_one_add_X_pow]

theorem binary_constant (r : ℕ) : (binaryFactor r).coeff 0 = 1 := by
  induction r with
  | zero => simp [binaryFactor]
  | succ r ih =>
    simp [binaryFactor,pow_two,mul_coeff_zero,ih,coeff_monomial]

theorem geometric_constant (r : ℕ) : (geometricBasis r).coeff 0=1 := by
  induction r with
  | zero => simp [geometricBasis]
  | succ r ih => simp [geometricBasis,mul_coeff_zero,ih,binary_constant]

open GovernedDiscovery.Hanna

/-- The exact central valuation follows from the strict divisibility
of every positive-index gamma coefficient. Zeros in the remainder are harmless. -/
theorem central_from_strict (M : ℕ) (B : ZPoly) (hb : B.natDegree≤M) (h0 : B.coeff 0=1)
    (hs : ∀ j, 0<j → (2:ℤ)^(ones j+1) ∣ B.coeff j) :
    (lift (2*M) B).coeff M ≠ 0 ∧
      ((lift (2*M) B).coeff M).natAbs.factorization 2=ones M := by
  let f (j : ℕ) := B.coeff j * (((2*(M-j)).choose (M-j) : ℕ) : ℤ)
  have eq0 : f 0 = ((2*M).choose M : ℤ) := by simp [f,h0]
  have pos (n : ℕ) : 0 < (2*n).choose n := Nat.choose_pos (by omega)
  have nz : f 0 ≠ 0 := by rw [eq0]; exact_mod_cast (pos M).ne'
  have val : (f 0).natAbs.factorization 2=ones M := by simpa [eq0,v₂] using central_valuation M
  have hmin (j : ℕ) (hj : j∈Finset.range (M+1)) (jne : j≠0) (nzj : f j ≠ 0) :
      (f 0).natAbs.factorization 2 < (f j).natAbs.factorization 2 := by
    have hjm : j≤M := by simpa using Finset.mem_range.mp hj
    have low := ones_add_le j (M-j)
    rw [Nat.add_sub_of_le hjm] at low
    have flex : (2:ℤ)^(ones (M-j)) ∣ (((2*(M-j)).choose (M-j) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization (pos (M-j)).ne').mpr
        (le_of_eq (central_valuation (M-j)).symm)
    have full := mul_dvd_mul (hs j (by omega)) flex
    rw [← pow_add] at full
    have extract := (UniqueMinimum.pow_dvd_iff_order Nat.prime_two (f j) nzj
      (ones j+1+ones (M-j))).mp full
    omega
  have out := UniqueMinimum.prime_order_sum Nat.prime_two (Finset.range (M+1)) f
    (i:=0) (by simp) nz hmin
  rw [central_formula M B hb,val] at *
  exact out

open GovernedDiscovery.WeightedPolynomial

private theorem weighted_one : Weighted (1:ZPoly) := by
  intro n
  cases n <;> simp [coeff_one,ones]

private theorem ones_two_pow (r : ℕ) : ones (2^r)=1 := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ,Nat.mul_comm,ones_double,ih]

theorem binary_weighted (r : ℕ) : Weighted (binaryFactor r) := by
  induction r with
  | zero => exact weighted_one
  | succ r ih =>
    intro n
    rw [binaryFactor,coeff_sub]
    apply dvd_sub ((weighted_pow _ ih 2) n)
    rw [coeff_monomial]
    split
    · next e => subst n; simp [ones_two_pow]
    · exact dvd_zero _

theorem geometric_weighted (r : ℕ) : Weighted (geometricBasis r) := by
  induction r with
  | zero => exact weighted_one
  | succ r ih => exact weighted_mul _ _ ih (binary_weighted r)

/-- For every geometric length 2^r, including 1, and every even exponent 2m,
the literal central coefficient has binary valuation s₂((2^r-1)m). -/
theorem integer_central_valuation (r m : ℕ) :
    ((geometric r)^(2*m)).coeff ((2^r-1)*m) ≠ 0 ∧
    (((geometric r)^(2*m)).coeff ((2^r-1)*m)).natAbs.factorization 2=ones ((2^r-1)*m) := by
  let d := 2^r-1
  let B := geometricBasis r
  have bound := geometric_bound r
  have hdeg : (B^(2*m)).natDegree ≤ d*m := by
    calc (B^(2*m)).natDegree ≤ (2*m)*B.natDegree := natDegree_pow_le
         _ = m*(2*B.natDegree) := by ring
         _ ≤ m*d := Nat.mul_le_mul_left _ bound
         _ = d*m := Nat.mul_comm _ _
  have unit : (B^(2*m)).coeff 0=1 := by
    change constantCoeff (B^(2*m))=1
    rw [map_pow]
    have ez : constantCoeff B=1 := geometric_constant r
    simp [ez]
  have h := central_from_strict (d*m) (B^(2*m)) hdeg unit
    (weighted_even_power B (geometric_weighted r) m)
  rw [show 2*(d*m)=(2*m)*d by ring, lift_pow d B bound, lift_geometric] at h
  exact h

/-- The source in the ordinary semiring of natural-coefficient polynomials. -/
noncomputable def centralCoeff (r n : ℕ) : ℕ :=
  (((∑ i ∈ Finset.range (2^r), (X : ℕ[X])^i)^n).coeff (((2^r-1)*n)/2))

theorem central_even (r m : ℕ) :
    0 < centralCoeff r (2*m) ∧
    (centralCoeff r (2*m)).factorization 2=ones ((2^r-1)*m) := by
  let P : ℕ[X] := ∑ i ∈ Finset.range (2^r), X^i
  have mapP : P.map (Nat.castRingHom ℤ)=geometric r := by
    simp [P,geometric,Polynomial.map_sum]
  have idx : (2^r-1)*(2*m)/2=(2^r-1)*m := by
    rw [show (2^r-1)*(2*m)=((2^r-1)*m)*2 by ring, Nat.mul_div_cancel _ (by decide)]
  have tr : (centralCoeff r (2*m) : ℤ) = ((geometric r)^(2*m)).coeff ((2^r-1)*m) := by
    unfold centralCoeff
    rw [idx]
    change (Nat.castRingHom ℤ) ((P^(2*m)).coeff _) = _
    rw [← Polynomial.coeff_map, Polynomial.map_pow,mapP]
  have h := integer_central_valuation r m
  rw [← tr] at h
  exact ⟨Nat.pos_of_ne_zero (by simpa using h.1), by simpa using h.2⟩

theorem a402341 (m : ℕ) : 0<centralCoeff 4 (2*m) ∧
    (centralCoeff 4 (2*m)).factorization 2=ones (15*m) := central_even 4 m

#print axioms central_even
#print axioms a402341
end GovernedDiscovery.CentralGeometric
