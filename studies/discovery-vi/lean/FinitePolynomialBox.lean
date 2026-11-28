import Mathlib.Algebra.MvPolynomial.Basic

/-! A polynomial with support inside a finite coordinate box is determined
by a finite array of coefficients. -/

namespace GovernedDiscovery.FinitePolynomialBox
variable {R : Type*} [CommSemiring R]

def Bounded (b : ℕ) (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ x ∈ P.support, ∀ i, x i ≤ b

private noncomputable def index (b : ℕ) (x : Fin 2 → Fin (b+1)) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (x i).val)

noncomputable def coefficientTable {b : ℕ} (P : {P : MvPolynomial (Fin 2) R // Bounded b P}) :
    (Fin 2 → Fin (b+1)) → R := fun x => P.val.coeff (index b x)

theorem coefficientTable_injective (b : ℕ) :
    Function.Injective (coefficientTable (R:=R) (b:=b)) := by
  classical
  intro P Q eq
  apply Subtype.ext
  apply MvPolynomial.ext
  intro x
  by_cases hx : ∀ i, x i ≤ b
  · let y : Fin 2 → Fin (b+1) := fun i => ⟨x i, Nat.lt_succ_of_le (hx i)⟩
    have hy : index b y=x := by
      apply Finsupp.ext
      intro i
      simp [index,y]
    simpa only [coefficientTable,hy] using congrFun eq y
  · have outside (T : {T : MvPolynomial (Fin 2) R // Bounded b T}) :
        T.val.coeff x=0 := by
      by_contra h
      exact hx (T.property x (MvPolynomial.mem_support_iff.mpr h))
    exact (outside P).trans (outside Q).symm

instance (b : ℕ) [Finite R] : Finite {P : MvPolynomial (Fin 2) R // Bounded b P} :=
  Finite.of_injective _ (coefficientTable_injective b)

#print axioms coefficientTable_injective
end GovernedDiscovery.FinitePolynomialBox
