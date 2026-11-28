import PointedCoefficients

/-!
The coefficients in B = c + x Φ(B)(x^p), where Φ acts on coefficients.
The coefficient at the k-th repunit equals the k-th iterate of Φ on c.
When Φ fixes zero and one and c=1, the support and the coefficient values
agree with the untwisted pointed series even if Φ moves other coefficients.
-/

namespace GeneralizedParity

/-- Repeatedly apply the coefficient map, starting at the constant term. -/
def iterateCoefficient (φ : α → α) (c : α) : Nat → α
  | 0 => c
  | k+1 => φ (iterateCoefficient φ c k)

/-- The coefficient on each repunit is determined solely by the orbit of b(0).
No condition is required on the action of φ on zero or one. -/
theorem twisted_orbit_at {α : Type u} [OfNat α 0] {p : Nat} (hp : 0 < p)
    (b : Nat → α) (φ : α → α)
    (step : ∀ n, b (n+1) = if p ∣ n then φ (b (n/p)) else 0) (k : Nat) :
    b (repunitIndex p k) = iterateCoefficient φ (b 0) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repunitIndex, step, if_pos (Nat.dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp, ih, iterateCoefficient]

/-- At every other index a zero propagates from a failed divisibility test. -/
theorem twisted_zero_off {α : Type u} [OfNat α 0] {p : Nat} (hp : 0 < p)
    (b : Nat → α) (φ : α → α) (hφ0 : φ 0=0)
    (step : ∀ n, b (n+1) = if p ∣ n then φ (b (n/p)) else 0) (n : Nat)
    (outside : ¬ ∃ k, n=repunitIndex p k) : b n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (outside ⟨0,rfl⟩)
    | succ n =>
      rw [step]
      by_cases dvd : p ∣ n
      · rw [if_pos dvd]
        have tail : ¬ ∃ k, n/p=repunitIndex p k := fun h =>
          outside ((index_succ_iff hp n).mpr ⟨dvd,h⟩)
        rw [ih (n/p) (Nat.lt_succ_of_le (Nat.div_le_self n p)) tail, hφ0]
      · rw [if_neg dvd]

/-- Full support formula for an arbitrary initial coefficient, allowing some
of its iterates under φ to vanish. -/
theorem twisted_support_iff {α : Type u} [OfNat α 0] {p : Nat} (hp : 0 < p)
    (b : Nat → α) (φ : α → α) (hφ0 : φ 0=0)
    (step : ∀ n, b (n+1) = if p ∣ n then φ (b (n/p)) else 0) (n : Nat) :
    b n ≠ 0 ↔ ∃ k, n=repunitIndex p k ∧ iterateCoefficient φ (b 0) k ≠ 0 := by
  constructor
  · intro nz
    by_cases on : ∃ k, n=repunitIndex p k
    · obtain ⟨k,rfl⟩ := on
      exact ⟨k,rfl,fun h => nz ((twisted_orbit_at hp b φ step k).trans h)⟩
    · exact False.elim (nz (twisted_zero_off hp b φ hφ0 step n on))
  · rintro ⟨k,rfl,nz⟩
    rwa [twisted_orbit_at hp b φ step]

theorem twisted_coeff_values {α : Type u} [OfNat α 0] [OfNat α 1] {p : Nat}
    (hp : 0 < p) (b : Nat → α) (initial : b 0=1) (φ : α → α)
    (hφ0 : φ 0=0) (hφ1 : φ 1=1)
    (step : ∀ n, b (n+1) = if p ∣ n then φ (b (n/p)) else 0) (n : Nat) :
    ((∃ k, n=repunitIndex p k) → b n=1) ∧
    ((¬ ∃ k, n=repunitIndex p k) → b n=0) := by
  refine ⟨?_,twisted_zero_off hp b φ hφ0 step n⟩
  rintro ⟨k,rfl⟩
  rw [twisted_orbit_at hp b φ step, initial]
  induction k with
  | zero => rfl
  | succ k ih => rw [iterateCoefficient, ih, hφ1]

/-- For constant coefficient 1, the twisted and untwisted recurrence have
the same solutions. The map φ need only fix the two distinguished values. -/
theorem twisted_step_iff {α : Type u} [OfNat α 0] [OfNat α 1] {p : Nat}
    (hp : 0 < p) (b : Nat → α) (initial : b 0=1) (φ : α → α)
    (hφ0 : φ 0=0) (hφ1 : φ 1=1) :
    (∀ n, b (n+1) = if p ∣ n then φ (b (n/p)) else 0) ↔
    (∀ n, b (n+1) = if p ∣ n then b (n/p) else 0) := by
  constructor
  · intro twist
    exact (recurrence_of_coeff_values hp b
      (twisted_coeff_values hp b initial φ hφ0 hφ1 twist)).2
  · intro plain n
    have fixed (m : Nat) : φ (b m) = b m := by
      obtain ⟨on,off⟩ := coeff_values hp b initial plain m
      by_cases inside : ∃ k, m=repunitIndex p k
      · rw [on inside,hφ1]
      · rw [off inside,hφ0]
    rw [plain n, fixed]

#print axioms twisted_orbit_at
#print axioms twisted_zero_off
#print axioms twisted_support_iff
#print axioms twisted_coeff_values
#print axioms twisted_step_iff

end GeneralizedParity
