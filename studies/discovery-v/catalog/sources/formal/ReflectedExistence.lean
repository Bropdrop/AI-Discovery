import ReflectedSource

/-! Constructive coefficient recursion for reflected source equations over the integers. -/

namespace GovernedDiscovery.ReflectedSource

open PowerSeries

private def Agree {R : Type*} [CommSemiring R] (n : ℕ) (A B : PowerSeries R) : Prop :=
  ∀ i < n, coeff i A = coeff i B

private noncomputable def causalCoefficient {R : Type*} [CommSemiring R]
    (F : PowerSeries R → PowerSeries R) (n : ℕ) : R :=
  coeff n (F (mk fun j => if _hj : j<n then causalCoefficient F j else 0))
termination_by n

/-- A map whose nth output depends only on inputs below n has a unique power-series fixed point. -/
theorem existsUnique_strictly_causal {R : Type*} [CommSemiring R]
    (F : PowerSeries R → PowerSeries R)
    (causal : ∀ n A B, (∀ i < n, coeff i A = coeff i B) → coeff n (F A) = coeff n (F B)) :
    ∃! A : PowerSeries R, A=F A := by
  let A : PowerSeries R := mk (causalCoefficient F)
  have fixed : A=F A := by
    ext n
    change coeff n (mk _) = _
    rw [coeff_mk, causalCoefficient]
    apply causal
    intro j hj
    simp only [A, coeff_mk, dif_pos hj]
  refine ⟨A,fixed,?_⟩
  intro B hB
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    calc
      coeff n B = coeff n (F B) := congrArg (coeff n) hB
      _ = coeff n (F A) := causal n B A ih
      _ = _ := congrArg (coeff n) fixed.symm

private theorem agree_mul {R : Type*} [CommSemiring R] {n : ℕ} {A B C D : PowerSeries R}
    (hAB : Agree n A B) (hCD : Agree n C D) : Agree n (A*C) (B*D) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ hjk
  have eq : j+k=i := Finset.mem_antidiagonal.mp hjk
  rw [hAB j (by omega), hCD k (by omega)]

private noncomputable def reflectedMap (b : ℤ) (A : PowerSeries ℤ) :=
  1 + X*((evenPart A)^2+C b*evenPart A*oddPart A+(oddPart A)^2)

/-- All integer parameters b, including the three reflected archive entries. -/
theorem existsUnique_relation (b : ℤ) : ∃! A : PowerSeries ℤ, Relation A b := by
  apply existsUnique_strictly_causal (reflectedMap b)
  intro n A B agree
  cases n with
  | zero => simp [reflectedMap]
  | succ n =>
    have even : Agree (n+1) (evenPart A) (evenPart B) :=
      fun i hi => by simp only [evenPart, coeff_mk, agree i hi]
    have odd : Agree (n+1) (oddPart A) (oddPart B) :=
      fun i hi => by simp only [oddPart, map_sub, agree i hi, even i hi]
    have evenSquare := agree_mul even even n (by omega)
    have oddSquare := agree_mul odd odd n (by omega)
    have mixed := agree_mul even odd n (by omega)
    simp only [reflectedMap, map_add, coeff_succ_X_mul, pow_two, mul_assoc, coeff_C_mul,
      evenSquare, oddSquare, mixed]

theorem a368633_relation_iff (A : PowerSeries ℤ) :
    (A=1+2*X*A^2-X*(rescale (-1 : ℤ) A)^2) ↔ Relation A 6 := by
  refine ⟨a368633_relation A, ?_⟩
  intro h
  rw [reflected_parts]
  unfold Relation at h
  simp only [map_ofNat] at h
  linear_combination h + (2*X*(A+evenPart A+oddPart A))*(sum_parts A)

theorem a368634_relation_iff (A : PowerSeries ℤ) :
    (2*(A-1)=X*(3*A^2-(rescale (-1 : ℤ) A)^2)) ↔ Relation A 4 := by
  refine ⟨a368634_relation A, ?_⟩
  intro h
  rw [reflected_parts]
  unfold Relation at h
  simp only [map_ofNat] at h
  linear_combination 2*h + (3*X*(A+evenPart A+oddPart A))*(sum_parts A)

theorem a369083_relation_iff (A : PowerSeries ℤ) :
    (4*(A-1)=X*(5*A^2-(rescale (-1 : ℤ) A)^2)) ↔ Relation A 3 := by
  refine ⟨a369083_relation A, ?_⟩
  intro h
  rw [reflected_parts]
  unfold Relation at h
  simp only [map_ofNat] at h
  linear_combination 4*h + (5*X*(A+evenPart A+oddPart A))*(sum_parts A)

theorem a368633_existsUnique :
    ∃! A : PowerSeries ℤ, A=1+2*X*A^2-X*(rescale (-1 : ℤ) A)^2 := by
  simpa only [a368633_relation_iff] using existsUnique_relation 6

theorem a368634_existsUnique :
    ∃! A : PowerSeries ℤ, 2*(A-1)=X*(3*A^2-(rescale (-1 : ℤ) A)^2) := by
  simpa only [a368634_relation_iff] using existsUnique_relation 4

theorem a369083_existsUnique :
    ∃! A : PowerSeries ℤ, 4*(A-1)=X*(5*A^2-(rescale (-1 : ℤ) A)^2) := by
  simpa only [a369083_relation_iff] using existsUnique_relation 3

#print axioms existsUnique_strictly_causal
#print axioms existsUnique_relation
#print axioms a368633_existsUnique
#print axioms a368634_existsUnique
#print axioms a369083_existsUnique

end GovernedDiscovery.ReflectedSource
