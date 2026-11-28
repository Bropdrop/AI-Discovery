import CartierDigitMachine
import FinitePolynomialBox
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Finite Cartier machines for rational bivariate diagonals

The state type consists of two-variable polynomials in a fixed degree box.
Its explicit digit transition is bounded multiplication followed by a
Cartier section. Reading the usual base-p digits produces the coefficient
of the original rational diagonal at every index.
-/

namespace GovernedDiscovery.MultivariateCartier
open MvPowerSeries
open GovernedDiscovery.FinitePolynomialBox (Bounded)
variable {R : Type*} [CommRing R]
local notation "Poly" => MvPolynomial (Fin 2)
local notation "Series" => MvPowerSeries (Fin 2)

private theorem bounded_of_degree (P : Poly R) (b : ℕ) (h : P.totalDegree≤b) : Bounded b P :=
  fun _ hn i => (MvPolynomial.le_degreeOf_of_mem_support i hn).trans
    ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)

private theorem trunc_bounded (A : Series R) (b : ℕ) :
    Bounded b (trunc' R (diagonalExponent b) A) := by
  intro n hn i
  have h := MvPolynomial.mem_support_iff.mp hn
  rw [coeff_trunc'] at h
  have inside : n≤diagonalExponent b := by
    by_contra bad
    exact h (if_neg bad)
  exact inside i

/-- All polynomial numerators in a fixed box form the finite state type. -/
abbrev BoxState (R : Type*) [CommRing R] (b : ℕ) := {T : Poly R // Bounded b T}

/-- Multiply by the denominator factor, extract the digit residue and
store the resulting numerator polynomial in the same finite box. -/
noncomputable def boxStep (p m b : ℕ) (Q : Poly R) (T : BoxState R b) (d : Fin p) :
    BoxState R b :=
  let F := sectionAt p (diagonalExponent d.val) ((T.val*Q^((p-1)*m) : Poly R) : Series R)
  ⟨trunc' R (diagonalExponent b) F, trunc_bounded F b⟩

/-- The truncation in boxStep loses no coefficients under the explicit bound. -/
theorem boxStep_value (p m b : ℕ) (hp : 0<p) (Q : Poly R) (hq : m*Q.totalDegree≤b)
    (T : BoxState R b) (d : Fin p) :
    ((boxStep p m b Q T d).val : Series R)=
      sectionAt p (diagonalExponent d.val) ((T.val : Series R)*(Q : Series R)^((p-1)*m)) := by
  let P := T.val*Q^((p-1)*m)
  rw [← MvPolynomial.coe_pow,← MvPolynomial.coe_mul]
  ext n
  change coeff n ((trunc' R (diagonalExponent b)
      (sectionAt p (diagonalExponent d.val) (P : Series R)) : Poly R) : Series R) =
    coeff n (sectionAt p (diagonalExponent d.val) (P : Series R))
  rw [MvPolynomial.coeff_coe,coeff_trunc']
  split
  · rfl
  · rename_i outside
    symm
    rw [coeff_section,MvPolynomial.coeff_coe]
    by_contra nonzero
    apply outside
    intro i
    have mem := MvPolynomial.mem_support_iff.mpr nonzero
    have boundT : T.val.degreeOf i ≤ b := MvPolynomial.degreeOf_le_iff.mpr (fun n h => T.property n h i)
    have boundQ : m * Q.degreeOf i ≤ b := (Nat.mul_le_mul_left m
      (MvPolynomial.degreeOf_le_totalDegree Q i)).trans hq
    have hdeg : P.degreeOf i ≤ b+(p-1)*b := by
      apply (MvPolynomial.degreeOf_mul_le i T.val (Q^((p-1)*m))).trans
      apply Nat.add_le_add boundT
      apply (MvPolynomial.degreeOf_pow_le i Q ((p-1)*m)).trans
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ boundQ
    have h := (MvPolynomial.le_degreeOf_of_mem_support i mem).trans hdeg
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,
      diagonalExponent_apply] at h
    have right : b+(p-1)*b=p*b := by
      rw [Nat.add_comm,← Nat.succ_mul,show (p-1).succ=p by omega]
    rw [right] at h
    exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h) hp

/-- A predictable box bound for starting from a rational representation A·Q=P. -/
noncomputable def boxBound (m : ℕ) (P Q : Poly R) : ℕ :=
  max (P*Q^(m-1)).totalDegree (m*Q.totalDegree)

/-- A finite-state digit representation with a concrete polynomial box,
initial state, digit transition, output, and correctness on all words. -/
theorem finite_rational_diagonal (p : ℕ) (hp : p.Prime) (k : ℕ)
    (P Q : Poly (ZMod (p^(k+1)))) (A : Series (ZMod (p^(k+1))))
    (hq : constantCoeff (Q : Series (ZMod (p^(k+1)))) = 1) (hA : A*(Q : Series (ZMod (p^(k+1))))=P) :
    let m := p^k
    let b := boxBound m P Q
    ∃ start : BoxState (ZMod (p^(k+1))) b,
      Finite (BoxState (ZMod (p^(k+1))) b) ∧
      ∀ w : List (Fin p),
        MvPolynomial.coeff 0 ((w.foldl (boxStep p m b Q) start).val) =
          coeff (diagonalExponent (Nat.ofDigits p (w.map Fin.val))) A := by
  let _ : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let m := p^k
  let b := boxBound m P Q
  let start : BoxState (ZMod (p^(k+1))) b :=
    ⟨P*Q^(m-1),bounded_of_degree _ _ (Nat.le_max_left ..)⟩
  have bounds : m*Q.totalDegree≤b := Nat.le_max_right ..
  have hs : A*(Q : Series (ZMod (p^(k+1))))^m = (start.val : Series (ZMod (p^(k+1)))) := by
    have ex : m=(m-1)+1 := by have pos : 0<m := pow_pos hp.pos _; omega
    calc A*(Q : Series (ZMod (p^(k+1))))^m = (A*(Q : Series (ZMod (p^(k+1)))))*(Q : Series (ZMod (p^(k+1))))^(m-1) := by
           have hx := (congrArg (fun i : ℕ => (Q : Series (ZMod (p^(k+1))))^i) ex).trans
             (pow_succ' (Q : Series (ZMod (p^(k+1)))) (m-1))
           simpa only [mul_assoc] using congrArg (A*·) hx
         _ = _ := by rw [hA]; simp only [start,MvPolynomial.coe_mul,MvPolynomial.coe_pow]
  refine ⟨start,inferInstance,?_⟩
  intro w
  have hw := word_correct p hp k (Q : Series (ZMod (p^(k+1)))) hq
    (fun T : BoxState (ZMod (p^(k+1))) b => (T.val : Series (ZMod (p^(k+1)))))
    (boxStep p m b Q) (boxStep_value p m b hp.pos Q bounds) start A hs w
  rw [← coeff_zero_eq_constantCoeff,MvPolynomial.coeff_coe] at hw
  exact hw

/-- Every natural index is covered by the canonical base-p digit list. -/
theorem finite_rational_diagonal_nat (p : ℕ) (hp : p.Prime) (k : ℕ)
    (P Q : Poly (ZMod (p^(k+1)))) (A : Series (ZMod (p^(k+1))))
    (hq : constantCoeff (Q : Series (ZMod (p^(k+1)))) = 1) (hA : A*(Q : Series (ZMod (p^(k+1))))=P) :
    let m := p^k
    let b := boxBound m P Q
    ∃ start : BoxState (ZMod (p^(k+1))) b,
      Finite (BoxState (ZMod (p^(k+1))) b) ∧
      ∀ n : ℕ, MvPolynomial.coeff 0 (((digits p hp.one_lt n).foldl (boxStep p m b Q) start).val) =
        coeff (diagonalExponent n) A := by
  obtain ⟨s,finite,w⟩ := finite_rational_diagonal p hp k P Q A hq hA
  exact ⟨s,finite,fun n => by simpa only [digits_value] using w (digits p hp.one_lt n)⟩

#print axioms boxStep_value
#print axioms finite_rational_diagonal
#print axioms finite_rational_diagonal_nat
end GovernedDiscovery.MultivariateCartier
