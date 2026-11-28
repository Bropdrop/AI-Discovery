import ZeroDivisorDrivers
import Mathlib.RingTheory.PowerSeries.Expand

/-! Nonunit slopes can destroy bounded-driver rigidity even at full infinite repunit support. -/

namespace GovernedDiscovery.ZeroDivisorDrivers

open PowerSeries GeneralizedParity

/-- The distinct pointed drivers 3+Y² and 3+2Y+Y² both give the series with coefficient
3 at each positive binary repunit and 0 elsewhere. Their common slope is a zero divisor. -/
theorem pointed_zero_divisor_full_support :
    ∃ S : PowerSeries (ZMod 6),
      S = X * (C 3 + S^2) ∧ S = X * (C 3 + (C 2*S+S^2)) ∧
      ∀ n : ℕ, ((∃ k, n = repunitIndex 2 (k+1)) → coeff n S = 3) ∧
        ((¬∃ k, n = repunitIndex 2 (k+1)) → coeff n S = 0) := by
  obtain ⟨_, B, hB, _, vals⟩ := equal_infinite_series_mod_six
  have hB' : B = C 3 + X*B^2 := by simpa using hB
  let E := expand 2 (by decide) B
  let S := X * E
  have hE : E = C 3 + X^2*E^2 := by
    calc
      E = expand 2 (by decide) (C 3 + X * B^2) := congrArg (expand 2 (by decide)) hB'
      _ = _ := by rw [map_add, map_mul, map_pow, expand_C, expand_X]
  have fixed : S = X * (C 3 + S^2) := by
    change X*E = X*(C 3 + (X*E)^2)
    rw [mul_pow, ← hE]
  have annB : C (2 : ZMod 6)*B = 0 := by
    ext n
    rw [coeff_C_mul, map_zero]
    by_cases on : ∃ k, n=repunitIndex 2 k
    · rw [(vals n).1 on]; decide
    · rw [(vals n).2 on, mul_zero]
  have annE : C (2 : ZMod 6)*E = 0 := by
    calc
      _ = expand 2 (by decide) (C 2 * B) := by rw [map_mul, expand_C]
      _ = expand 2 (by decide) (0 : PowerSeries (ZMod 6)) := congrArg (expand 2 (by decide)) annB
      _ = 0 := map_zero _
  have annS : C (2 : ZMod 6)*S = 0 := by
    change C 2 * (X*E) = 0
    rw [mul_left_comm, annE, mul_zero]
  refine ⟨S, fixed, by simpa [annS] using fixed, ?_⟩
  intro n
  cases n with
  | zero => simp [S, coeff_zero_X_mul, repunitIndex]
  | succ n =>
    change ((_ → coeff (n+1) (X*E) = 3) ∧ (_ → coeff (n+1) (X*E) = 0))
    rw [coeff_succ_X_mul]
    by_cases dv : 2 ∣ n
    · obtain ⟨i,rfl⟩ := dv
      have idx : (∃ k, 2*i+1=repunitIndex 2 (k+1)) ↔ ∃ k, i=repunitIndex 2 k := by
        constructor
        · rintro ⟨k,h⟩; exact ⟨k,by change 2*i+1=2*repunitIndex 2 k+1 at h; omega⟩
        · rintro ⟨k,rfl⟩; exact ⟨k,rfl⟩
      have ci : coeff (2*i) E = coeff i B := coeff_expand_mul ..
      exact ⟨fun h => ci.trans ((vals i).1 (idx.mp h)),
        fun h => ci.trans ((vals i).2 (mt idx.mpr h))⟩
    · have absent : ¬ ∃ k, n+1=repunitIndex 2 (k+1) := by
        rintro ⟨k,h⟩; exact dv ⟨repunitIndex 2 k,Nat.succ.inj h⟩
      have cz : coeff n E = 0 := coeff_expand_of_not_dvd 2 (by decide) B dv
      exact ⟨fun h => (absent h).elim, fun _ => cz⟩

/-- Modulo four, slope 2 and the quadratic driver give only the single term 2X. -/
theorem pointed_zero_divisor_collapse :
    let S := (C (2 : ZMod 4) : PowerSeries (ZMod 4)) * X
    S = X * (C 2 + S^2) ∧ S = X * C 2 ∧ ∀ n, coeff (n+2) S = 0 := by
  have hz : (C (2 : ZMod 4) : PowerSeries (ZMod 4))^2 = 0 := by
    rw [← map_pow]; exact (congrArg C (by decide : (2 : ZMod 4)^2 = 0)).trans (map_zero _)
  dsimp only
  refine ⟨by rw [mul_pow, hz, zero_mul, add_zero, mul_comm], mul_comm _ _, ?_⟩
  intro n
  rw [coeff_C_mul, coeff_X, if_neg (by omega), mul_zero]

#print axioms pointed_zero_divisor_full_support
#print axioms pointed_zero_divisor_collapse

end GovernedDiscovery.ZeroDivisorDrivers
