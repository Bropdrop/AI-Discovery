import CartierPrimePower
import Mathlib.Data.Nat.Digits.Defs

/-! In dimension two a uniform-digit Cartier section reads the low digit
of the diagonal index. The section law identifies the exact value at
every word for any machine carrying valid polynomial-numerator states. -/

namespace GovernedDiscovery.MultivariateCartier
open MvPowerSeries

/-- Both exponent coordinates are n. -/
noncomputable def diagonalExponent (n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => n)

@[simp] theorem diagonalExponent_apply (n : ℕ) (i : Fin 2) : diagonalExponent n i=n := rfl

@[simp] theorem diagonalExponent_zero : diagonalExponent 0=0 := by ext; rfl

theorem diagonalExponent_step (p d n : ℕ) :
    diagonalExponent (d+p*n)=p • diagonalExponent n+diagonalExponent d := by
  ext i
  simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,diagonalExponent_apply]
  omega

/-- A standard least-significant-first digit list with range enforced in its type. -/
def digits (p : ℕ) (hp : 1<p) (n : ℕ) : List (Fin p) :=
  (Nat.digits p n).attach.map fun z => ⟨z.val,Nat.digits_lt_base hp z.property⟩

theorem digits_value (p : ℕ) (hp : 1<p) (n : ℕ) :
    Nat.ofDigits p ((digits p hp n).map Fin.val)=n := by
  simpa [digits, List.map_map, Function.comp_def] using Nat.ofDigits_digits p n

/-- A family of states with exact numerator updates recognizes the rational
diagonal on all finite input words, including words padded by high zeros. -/
theorem word_correct {S : Type*} (p : ℕ) (hp : p.Prime) (k : ℕ)
    (Q : MvPowerSeries (Fin 2) (ZMod (p^(k+1)))) (hq : constantCoeff Q=1)
    (num : S → MvPowerSeries (Fin 2) (ZMod (p^(k+1)))) (step : S → Fin p → S)
    (updates : ∀ s (d : Fin p), num (step s d) =
      sectionAt p (diagonalExponent d.val) (num s*Q^((p-1)*p^k)))
    (s : S) (A : MvPowerSeries (Fin 2) (ZMod (p^(k+1)))) (hA : A*Q^(p^k)=num s)
    (w : List (Fin p)) :
    constantCoeff (num (w.foldl step s)) =
      coeff (diagonalExponent (Nat.ofDigits p (w.map Fin.val))) A := by
  induction w generalizing s A with
  | nil =>
    change constantCoeff (num s)=coeff (diagonalExponent 0) A
    rw [diagonalExponent_zero,coeff_zero_eq_constantCoeff,← hA,map_mul,map_pow,hq,one_pow,mul_one]
  | cons d w ih =>
    have hr (i : Fin 2) : diagonalExponent d.val i<p := d.isLt
    have hnext := (prime_power_transition p hp k (diagonalExponent d.val) hr Q (num s) A hA).trans
      (updates s d).symm
    rw [List.foldl_cons,ih (step s d) _ hnext,coeff_section,List.map_cons,
      Nat.ofDigits_cons,diagonalExponent_step]

#print axioms word_correct
end GovernedDiscovery.MultivariateCartier
