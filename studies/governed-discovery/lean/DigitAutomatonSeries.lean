import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Coefficients and power series of a digit automaton

Substitution X ↦ X^d is defined by its coefficients over a commutative semiring.
For commutative rings it agrees with Mathlib's power series expansion map.
-/

namespace GovernedDiscovery.DigitAutomaton
open PowerSeries

noncomputable def dilate {R : Type*} [CommSemiring R] (d : ℕ) (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k => if d ∣ k then coeff (k/d) F else 0

theorem dilate_eq_expand {R : Type*} [CommRing R] (d : ℕ) (hd : d ≠ 0) (F : PowerSeries R) :
    dilate d F = PowerSeries.expand d hd F := by
  ext k
  simp [dilate, PowerSeries.coeff_expand]

private theorem coeff_branch {R : Type*} [CommSemiring R] {d : ℕ} (hd : 0<d)
    (r t : Fin d) (n : ℕ) (F : PowerSeries R) :
    coeff (d*n+r.val) (X^t.val * dilate d F) = if t=r then coeff n F else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases eq : t = r
  · subst t
    simp [dilate, Nat.mul_div_cancel_left _ hd]
  · rw [if_neg eq]
    split_ifs with hle
    · rw [dilate, coeff_mk, if_neg]
      intro dvd
      obtain ⟨k,eqn⟩ := dvd
      have E : d*n+r.val = t.val+d*k := by omega
      have modEq := congrArg (fun v => v%d) E
      have vals : r.val=t.val := by
        simpa [Nat.add_comm (d*n), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt t.isLt] using modEq
      exact eq (Fin.ext vals.symm)
    · rfl

theorem coeff_section_sum {Q R : Type*} [CommSemiring R] {d : ℕ} (hd : 0<d)
    (step : Q → Fin d → Q) (F : Q → PowerSeries R) (q : Q) (n : ℕ) (r : Fin d) :
    coeff (d*n+r.val) (∑ t : Fin d, X^t.val * dilate d (F (step q t))) =
      coeff n (F (step q r)) := by
  classical
  simp [map_sum, coeff_branch hd r]

/-- Each summand occupies exactly one residue class. No finiteness assumption on
the state type Q is needed for this equivalence. -/
theorem digit_series_iff {Q R : Type*} [CommSemiring R] {d : ℕ} (hd : 0<d)
    (step : Q → Fin d → Q) (F : Q → PowerSeries R) :
    (∀ q, F q = ∑ r : Fin d, X^r.val * dilate d (F (step q r))) ↔
    ∀ q n (r : Fin d), coeff (d*n+r.val) (F q) = coeff n (F (step q r)) := by
  constructor
  · intro eqn q n r
    exact (congrArg (coeff (d*n+r.val)) (eqn q)).trans (coeff_section_sum hd step F q n r)
  · intro branches q
    apply PowerSeries.ext
    intro k
    let r : Fin d := ⟨k%d, Nat.mod_lt k hd⟩
    have split : k = d*(k/d)+r.val := (Nat.div_add_mod k d).symm
    conv => lhs; rw [split]
    conv => rhs; rw [split]
    rw [coeff_section_sum hd step F q (k/d) r]
    exact branches q (k/d) r

#print axioms dilate_eq_expand
#print axioms digit_series_iff
end GovernedDiscovery.DigitAutomaton
