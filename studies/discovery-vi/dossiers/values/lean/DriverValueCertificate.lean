import DriverValueRigidity
import CanonicalDriver
import Batteries.Data.Fin.Lemmas

/-! A bounded search produces the first unequal source coefficient or
certifies infinite equality. Over positive finite moduli the solutions
are additionally classified by unique reduced polynomial representatives. -/

namespace GovernedDiscovery.DriverValueRigidity
open PowerSeries PolynomialRigidity
variable {R : Type*} [CommRing R]

/-- Search precisely the indicated finite coefficient range in increasing order. -/
noncomputable def firstMismatch? [DecidableEq R] (P Q : Polynomial R) (d : ℕ) : Option (Fin (d+1)) :=
  Fin.find? (fun j : Fin (d+1) => decide ((P.coeff 0)^j.val*P.coeff j.val ≠
    (Q.coeff 0)^j.val*Q.coeff j.val))

theorem firstMismatch_none [DecidableEq R] (P Q : Polynomial R) (d : ℕ)
    (hp : P.natDegree≤d) (hq : Q.natDegree≤d) :
    firstMismatch? P Q d = none ↔ solution P=solution Q := by
  rw [solution_eq_iff_finite P Q d hp hq,firstMismatch?,Fin.find?_eq_none_iff]
  constructor
  · intro h j hj
    simpa using h ⟨j,by omega⟩
  · intro h j
    simp [h j (by omega)]

theorem firstMismatch_some [DecidableEq R] (P Q : Polynomial R) (d : ℕ) {j : Fin (d+1)}
    (h : firstMismatch? P Q d=some j) :
    (∀ i≤j.val, coeff i (solution P)=coeff i (solution Q)) ∧
    coeff (j.val+1) (solution P)-coeff (j.val+1) (solution Q) =
      (P.coeff 0)^j.val*P.coeff j.val-(Q.coeff 0)^j.val*Q.coeff j.val ∧
    coeff (j.val+1) (solution P)≠coeff (j.val+1) (solution Q) := by
  obtain ⟨bad,before⟩ := Fin.find?_eq_some_iff.mp h
  have hsmall (i : ℕ) (hi : i<j.val) : (signature P).coeff i=(signature Q).coeff i := by
    let u : Fin (d+1) := ⟨i,by omega⟩
    have lt : u<j := hi
    simpa only [signature_coeff,u,decide_eq_false_iff_not,not_not] using before u lt
  obtain ⟨lo,dis⟩ := first_signature_difference P Q _ _ (solution_equation P)
    (solution_equation Q) j.val hsmall
  simp only [signature_coeff] at dis
  refine ⟨lo,dis,?_⟩
  intro eq
  rw [eq,sub_self] at dis
  exact (of_decide_eq_true bad) (sub_eq_zero.mp dis.symm)

/-- Equality of the canonical polynomials is equivalent to equality of all
solution coefficients, including for zero slopes and composite moduli. -/
theorem solution_eq_iff_canonical {m : ℕ} (hm : 0<m) (P Q : Polynomial (ZMod m)) :
    solution P=solution Q ↔ CanonicalDriver.canonical m P=CanonicalDriver.canonical m Q :=
  (solution_eq_iff_weighted P Q).trans (CanonicalDriver.canonical_eq_iff_weighted hm P Q).symm

theorem unique_reduced_representative {m : ℕ} (hm : 0<m) (P : Polynomial (ZMod m)) :
    ∃! Q : Polynomial (ZMod m), solution Q=solution P ∧
      ∀ j, (Q.coeff j).val < CanonicalDriver.period m (Q.coeff 0).val j := by
  let Q := CanonicalDriver.canonical m P
  have hfixed : CanonicalDriver.canonical m Q=Q := CanonicalDriver.canonical_idempotent hm P
  refine ⟨Q,⟨(solution_eq_iff_canonical hm Q P).mpr hfixed,
    (CanonicalDriver.canonical_fixed_iff hm Q).mp hfixed⟩,?_⟩
  intro A hA
  have fixed := (CanonicalDriver.canonical_fixed_iff hm A).mpr hA.2
  exact fixed.symm.trans ((solution_eq_iff_canonical hm A P).mp hA.1)

#print axioms firstMismatch_none
#print axioms firstMismatch_some
#print axioms solution_eq_iff_canonical
#print axioms unique_reduced_representative
end GovernedDiscovery.DriverValueRigidity
