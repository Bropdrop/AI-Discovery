import PointedCoefficients
import Mathlib.RingTheory.PowerSeries.Expand

/-! The Cartier tail of a series supported on positive repunits. Missing
repunit coefficients are allowed, and unbounded support is preserved. -/

namespace GovernedDiscovery.SparseTail

open PowerSeries GeneralizedParity
variable {R : Type*} [CommRing R] {d : ℕ} {U : PowerSeries R}

def Thin (d : ℕ) (U : PowerSeries R) : Prop :=
  ∀ n, coeff n U ≠ 0 → ∃ k, n=repunitIndex d (k+1)

def Unbounded (U : PowerSeries R) : Prop := ∀ M, ∃ n, M<n ∧ coeff n U ≠ 0

noncomputable def tail (d : ℕ) (U : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if n=0 then 0 else coeff (d*n+1) U

@[simp] theorem coeff_zero_tail (d : ℕ) (U : PowerSeries R) : coeff 0 (tail d U)=0 := by
  simp [tail]

theorem coeff_tail_of_pos (d : ℕ) (U : PowerSeries R) {n : ℕ} (hn : 0<n) :
    coeff n (tail d U)=coeff (d*n+1) U := by simp [tail,hn.ne']

theorem decompose (hd : 1<d) (hU : Thin d U) :
    U = X*(C (coeff 1 U)+expand d (by omega) (tail d U)) := by
  ext n
  cases n with
  | zero =>
    have hz : coeff 0 U=0 := by
      by_contra h
      obtain ⟨k,hk⟩ := hU 0 h
      simp [repunitIndex] at hk
    rw [hz,coeff_zero_eq_constantCoeff]
    simp
  | succ n =>
    rw [coeff_succ_X_mul,map_add]
    by_cases hn : n=0
    · subst n
      have h0 := coeff_zero_tail d U
      rw [coeff_zero_eq_constantCoeff] at h0
      simp [coeff_zero_eq_constantCoeff,h0]
    · rw [coeff_C,if_neg hn,zero_add]
      by_cases h : d ∣ n
      · obtain ⟨a,rfl⟩ := h
        rw [coeff_expand_mul,coeff_tail_of_pos d U (by by_contra! hz; simp at hn; omega)]
      · rw [coeff_expand_of_not_dvd _ _ _ h]
        by_contra nonzero
        obtain ⟨k,eq⟩ := hU (n+1) nonzero
        exact h ⟨repunitIndex d k,Nat.succ.inj eq⟩

theorem tail_thin (hd : 1<d) (hU : Thin d U) : Thin d (tail d U) := by
  intro n hn
  have hp : 0<n := by
    by_contra! hz
    have h0 : n=0 := by omega
    exact hn (h0 ▸ coeff_zero_tail d U)
  rw [coeff_tail_of_pos d U hp] at hn
  obtain ⟨k,hk⟩ := hU (d*n+1) hn
  have he : n=repunitIndex d k := Nat.eq_of_mul_eq_mul_left (by omega : 0<d) (Nat.succ.inj hk)
  cases k with
  | zero => simp [repunitIndex] at he; omega
  | succ k => exact ⟨k,he⟩

theorem tail_unbounded (_hd : 1<d) (hU : Thin d U) (hUnb : Unbounded U) :
    Unbounded (tail d U) := by
  intro m
  obtain ⟨n,hn,hnz⟩ := hUnb (d*m+1)
  obtain ⟨k,rfl⟩ := hU n hnz
  change d*m+1 < d*repunitIndex d k+1 at hn
  have hprod : d*m < d*repunitIndex d k := by omega
  have large : m < repunitIndex d k := Nat.lt_of_mul_lt_mul_left hprod
  refine ⟨repunitIndex d k,large,?_⟩
  rw [coeff_tail_of_pos d U (by omega)]
  exact hnz

private theorem index_lower (hd : 1<d) (k : ℕ) : k ≤ repunitIndex d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change k+1 ≤ d*repunitIndex d k+1
    exact Nat.succ_le_succ (ih.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem unbounded_of_exact (hd : 1<d)
    (h : ∀ n, coeff n U ≠ 0 ↔ ∃ k, n=repunitIndex d (k+1)) : Unbounded U := by
  intro m
  exact ⟨repunitIndex d (m+1), index_lower hd (m+1), (h _).mpr ⟨m,rfl⟩⟩

#print axioms decompose
#print axioms tail_thin
#print axioms tail_unbounded
#print axioms unbounded_of_exact
end GovernedDiscovery.SparseTail
