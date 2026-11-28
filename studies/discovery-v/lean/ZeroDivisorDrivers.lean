import FrobeniusOverRing
import PrescribedCorrection
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Two nonunit-constant examples: identical infinite repunit series for distinct drivers
modulo six, and a constant solution modulo four. -/

namespace GovernedDiscovery.ZeroDivisorDrivers

open PowerSeries GeneralizedParity

private theorem parity_lift (n : ℕ) :
    (((n : ZMod 2) = 1) → (3 : ZMod 6) * (n : ZMod 6) = 3) ∧
    (((n : ZMod 2) = 0) → (3 : ZMod 6) * (n : ZMod 6) = 0) := by
  have six : (6 : ZMod 6) = 0 := by decide
  constructor
  · intro h
    obtain ⟨k,hk⟩ := ZMod.natCast_eq_one_iff_odd.mp h
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    calc
      (3 : ZMod 6) * (2*(k : ZMod 6)+1) = 6*k+3 := by ring
      _ = _ := by rw [six, zero_mul, zero_add]
  · intro h
    obtain ⟨k,hk⟩ := ZMod.natCast_eq_zero_iff_even.mp h
    rw [hk, Nat.cast_add]
    calc
      (3 : ZMod 6) * ((k : ZMod 6)+k) = 6*k := by ring
      _ = _ := by rw [six, zero_mul]

/-- The two distinct degree-two drivers Y² and Y²+2Y have the same integer-mod-six
solution of constant 3. Its coefficients are exactly 3 at the binary repunits and 0 elsewhere. -/
theorem equal_infinite_series_mod_six :
    (Polynomial.X^2 : Polynomial (ZMod 6)) ≠ Polynomial.X^2 + Polynomial.C 2 * Polynomial.X ∧
    ∃ S : PowerSeries (ZMod 6),
      (S = C 3 + X * (Polynomial.X^2 : Polynomial (ZMod 6)).eval₂ C S) ∧
      (S = C 3 + X * (Polynomial.X^2 + Polynomial.C 2 * Polynomial.X :
        Polynomial (ZMod 6)).eval₂ C S) ∧
      ∀ n : ℕ, ((∃ k, n = repunitIndex 2 k) → coeff n S = 3) ∧
        ((¬∃ k, n = repunitIndex 2 k) → coeff n S = 0) := by
  constructor
  · intro h
    have z := congrArg (fun P : Polynomial (ZMod 6) => P.coeff 1) h
    have bad : (0 : ZMod 6) = 2 := by simpa [Polynomial.coeff_X_pow] using z
    exact (by decide : (0 : ZMod 6) ≠ 2) bad
  obtain ⟨A, ha, _⟩ := existsUnique_with_offset (R := ℕ) 2 0
  have hA : A = 1+X*A^2 := by simpa using ha
  let B := map (Nat.castRingHom (ZMod 6)) A
  let E := map (Nat.castRingHom (ZMod 2)) A
  have hB : B = 1 + X*B^2 := by simpa [B] using congrArg (map (Nat.castRingHom (ZMod 6))) hA
  have hE : E = 1 + X*E^2 := by simpa [E] using congrArg (map (Nat.castRingHom (ZMod 2))) hA
  have sparse := (ring_equation_iff_residues 2 1 E).mp (by simpa using hE)
  let S := C (3 : ZMod 6) * B
  have idempotent : (C (3 : ZMod 6) : PowerSeries (ZMod 6))^2 = C (3 : ZMod 6) := by
    rw [← map_pow]; exact congrArg C (by decide : (3 : ZMod 6)^2 = 3)
  have zero : (C (2 : ZMod 6) : PowerSeries (ZMod 6)) * C 3 = 0 := by
    rw [← map_mul]; exact (congrArg C (by decide : (2 : ZMod 6)*3 = 0)).trans (map_zero _)
  have fixed : S = C 3 + X*S^2 := by
    change C 3 * B = C 3 + X * (C 3 * B)^2
    rw [mul_pow, idempotent]
    calc
      _ = C 3 * (1 + X*B^2) := congrArg (C 3 * ·) hB
      _ = _ := by ring
  refine ⟨S, by simpa using fixed, ?_, ?_⟩
  · have ann : C (2 : ZMod 6)*S = 0 := by
      change C 2 * (C 3 * B) = 0
      rw [← mul_assoc, zero, zero_mul]
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, ann] using fixed
  · intro n
    have data := sparse n
    simp only [pow_one, E, coeff_map, Nat.coe_castRingHom] at data
    rw [show S = C 3 * B by rfl, coeff_C_mul]
    change ((∃ k, n = repunitIndex 2 k) → 3 * ((coeff n A : ℕ) : ZMod 6) = 3) ∧ _
    exact ⟨fun h => (parity_lift _).1 (data.1 h), fun h => (parity_lift _).2 (data.2 h)⟩

/-- A nilpotent constant can instead kill every positive-degree coefficient outright. -/
theorem constant_collapse_mod_four :
    let S := C (2 : ZMod 4)
    (S = C 2 + X * S^2) ∧ (S = C 2 + X * (0 : Polynomial (ZMod 4)).eval₂ C S) ∧
      coeff 0 S = 2 ∧ ∀ n : ℕ, coeff (n+1) S = 0 := by
  have h : (C (2 : ZMod 4) : PowerSeries (ZMod 4))^2 = 0 := by
    rw [← map_pow]; exact (congrArg C (by decide : (2 : ZMod 4)^2 = 0)).trans (map_zero _)
  simp [h]

#print axioms equal_infinite_series_mod_six
#print axioms constant_collapse_mod_four

end GovernedDiscovery.ZeroDivisorDrivers
