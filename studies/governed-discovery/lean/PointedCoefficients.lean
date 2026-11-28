import Std

/-!
Coefficients of the pointed series equation B(x) = 1 + x B(x^p).
No coefficient arithmetic or primality assumption is needed once the recurrence holds.
-/

namespace GeneralizedParity

/-- The empty repunit is zero. The next index has one more digit 1 in base p. -/
def repunitIndex (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => p * repunitIndex p k + 1

theorem repunitIndex_succ_add (p k : Nat) :
    repunitIndex p (k+1) = repunitIndex p k + p^k := by
  induction k with
  | zero => simp [repunitIndex]
  | succ k ih =>
    change p * repunitIndex p (k+1) + 1 = p * repunitIndex p k + 1 + p^(k+1)
    rw [ih, Nat.pow_succ', Nat.mul_add]
    omega

/-- Closed finite sum of the powers p^0 through p^(k−1). -/
theorem repunitIndex_eq_sum (p k : Nat) :
    repunitIndex p k = ((List.range k).map fun j => p^j).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repunitIndex_succ_add, ih, List.range_succ, List.map_append, List.sum_append_nat]
    simp

/-- An integral identity free of division, including at p=1. -/
theorem repunitIndex_mul_add_one {p : Nat} (hp : 0 < p) (k : Nat) :
    (p-1) * repunitIndex p k + 1 = p^k := by
  induction k with
  | zero => simp [repunitIndex]
  | succ k ih =>
    have split : p-1+1=p := by omega
    rw [repunitIndex, Nat.mul_add, Nat.mul_one, Nat.pow_succ', ← ih]
    grind

theorem repunitIndex_binary (k : Nat) : repunitIndex 2 k + 1 = 2^k := by
  simpa using repunitIndex_mul_add_one (by decide : 0 < 2) k

theorem index_iff_power {p : Nat} (hp : 1 < p) (n : Nat) :
    (∃ k, n=repunitIndex p k) ↔ ∃ k, (p-1)*n+1=p^k := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,repunitIndex_mul_add_one (by omega) k⟩
  · rintro ⟨k,h⟩
    have eq := repunitIndex_mul_add_one (show 0<p by omega) k
    exact ⟨k,Nat.mul_left_cancel (by omega : 0<p-1) (by omega)⟩

/-- Successor support indices have exactly one predecessor under n ↦ p*n+1. -/
theorem index_succ_iff {p : Nat} (hp : 0 < p) (n : Nat) :
    (∃ k, n+1=repunitIndex p k) ↔ p ∣ n ∧ ∃ k, n/p=repunitIndex p k := by
  constructor
  · rintro ⟨k,eq⟩
    cases k with
    | zero => simp [repunitIndex] at eq
    | succ k =>
      have e : n = p * repunitIndex p k := Nat.succ.inj eq
      exact ⟨⟨_,e⟩,k,by rw [e,Nat.mul_div_cancel_left _ hp]⟩
  · rintro ⟨dvd,k,eq⟩
    refine ⟨k+1,?_⟩
    rw [repunitIndex, ← eq, Nat.mul_div_cancel' dvd]

/-- Coefficients of B=1+x B(x^p) at and away from the repunit indices. -/
theorem coeff_values {α : Type u} [OfNat α 0] [OfNat α 1] {p : Nat}
    (hp : 0 < p) (b : Nat → α) (initial : b 0=1)
    (step : ∀ n : Nat, b (n+1) = if p ∣ n then b (n/p) else 0) (n : Nat) :
    ((∃ k, n=repunitIndex p k) → b n=1) ∧
    ((¬ ∃ k, n=repunitIndex p k) → b n=0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ => initial, fun h => False.elim (h ⟨0,rfl⟩)⟩
    | succ n =>
      rw [step, index_succ_iff hp]
      by_cases dvd : p ∣ n
      · simpa only [dvd, if_true, true_and] using
          ih (n/p) (Nat.lt_succ_of_le (Nat.div_le_self n p))
      · simp [dvd]

/-- Conversely, the specified values satisfy the pointed coefficient recurrence. -/
theorem recurrence_of_coeff_values {α : Type u} [OfNat α 0] [OfNat α 1] {p : Nat}
    (hp : 0 < p) (b : Nat → α)
    (values : ∀ n : Nat, ((∃ k, n=repunitIndex p k) → b n=1) ∧
      ((¬ ∃ k, n=repunitIndex p k) → b n=0)) :
    b 0=1 ∧ ∀ n : Nat, b (n+1) = if p ∣ n then b (n/p) else 0 := by
  refine ⟨(values 0).1 ⟨0,rfl⟩, ?_⟩
  intro n
  by_cases dvd : p ∣ n
  · rw [if_pos dvd]
    by_cases inside : ∃ k, n/p=repunitIndex p k
    · rw [(values (n+1)).1 ((index_succ_iff hp n).2 ⟨dvd,inside⟩), (values (n/p)).1 inside]
    · exact ((values (n+1)).2 (fun h => inside ((index_succ_iff hp n).1 h).2)).trans
        ((values (n/p)).2 inside).symm
  · rw [if_neg dvd]
    exact (values (n+1)).2 fun h => dvd ((index_succ_iff hp n).1 h).1

theorem coeff_ne_zero_iff {α : Type u} [OfNat α 0] [OfNat α 1] {p : Nat}
    (hp : 0 < p) (b : Nat → α) (initial : b 0=1)
    (step : ∀ n : Nat, b (n+1) = if p ∣ n then b (n/p) else 0)
    (nontrivial : (1:α) ≠ 0) (n : Nat) : b n ≠ 0 ↔ ∃ k, n=repunitIndex p k := by
  obtain ⟨on,off⟩ := coeff_values hp b initial step n
  constructor
  · intro h
    exact Classical.byContradiction fun missing => h (off missing)
  · intro h
    rw [on h]
    exact nontrivial

theorem coeff_one_iff {α : Type u} [OfNat α 0] [OfNat α 1] {p : Nat}
    (hp : 0 < p) (b : Nat → α) (initial : b 0=1)
    (step : ∀ n : Nat, b (n+1) = if p ∣ n then b (n/p) else 0)
    (nontrivial : (1:α) ≠ 0) (n : Nat) : b n=1 ↔ ∃ k, n=repunitIndex p k := by
  obtain ⟨on,off⟩ := coeff_values hp b initial step n
  refine ⟨fun h => Classical.byContradiction fun outside => ?_, on⟩
  exact nontrivial (h.symm.trans (off outside))

theorem coeff_one_iff_binary {α : Type u} [OfNat α 0] [OfNat α 1]
    (b : Nat → α) (initial : b 0=1)
    (step : ∀ n : Nat, b (n+1) = if 2 ∣ n then b (n/2) else 0)
    (nontrivial : (1:α) ≠ 0) (n : Nat) : b n=1 ↔ ∃ k, n+1=2^k := by
  rw [coeff_one_iff (by decide : 0<2) b initial step nontrivial, index_iff_power (by decide : 1<2)]
  simp

#print axioms repunitIndex_eq_sum
#print axioms repunitIndex_mul_add_one
#print axioms index_iff_power
#print axioms index_succ_iff
#print axioms coeff_values
#print axioms recurrence_of_coeff_values
#print axioms coeff_ne_zero_iff
#print axioms coeff_one_iff
#print axioms coeff_one_iff_binary

end GeneralizedParity
