import PointedCoefficients
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-! A three-term certificate for a geometric progression of gaps in any repunit set. -/
namespace GovernedDiscovery.RepunitGap
open GeneralizedParity

theorem repunit_add (d i h : ℕ) :
    repunitIndex d (i+h) = repunitIndex d i + d^i * repunitIndex d h := by
  induction h with
  | zero => simp [repunitIndex]
  | succ h ih =>
    rw [Nat.add_succ,repunitIndex_succ_add,repunitIndex_succ_add,ih,pow_add]
    ring

/-- If consecutive gaps of three increasing repunits have integer ratio b,
the full power d^(j-i) divides b. -/
theorem gap_ratio_dvd {d i j k b : ℕ} (hd : 1 < d) (hij : i < j) (hjk : j < k)
    (h : repunitIndex d k - repunitIndex d j =
      b * (repunitIndex d j - repunitIndex d i)) : d^(j-i) ∣ b := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
  have hj : j = i+(s+1) := by omega
  have hk : k = j+(t+1) := by omega
  have diff (a u : ℕ) : repunitIndex d (a+u) - repunitIndex d a = d^a * repunitIndex d u := by
    rw [repunit_add, Nat.add_sub_cancel_left]
  rw [hk,diff,hj,diff,pow_add] at h
  have hc : d^(s+1)*repunitIndex d (t+1) = b*repunitIndex d (s+1) := by
    apply Nat.eq_of_mul_eq_mul_left (n := d^i) (Nat.pow_pos (by omega : 0<d))
    calc d^i*(d^(s+1)*repunitIndex d (t+1)) = _ := (Nat.mul_assoc _ _ _).symm
         _ = _ := h
         _ = _ := by ring
  have cop : d.Coprime (repunitIndex d (s+1)) := by
    rw [repunitIndex,Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right d
  rw [hj, Nat.add_sub_cancel_left]
  exact (cop.pow_left (s+1)).dvd_of_dvd_mul_right ⟨_,hc.symm⟩

theorem prime_base_forced {d p i j k e : ℕ} (hd : 1 < d) (hp : p.Prime)
    (hij : i < j) (hjk : j < k)
    (h : repunitIndex d k - repunitIndex d j =
      p^e * (repunitIndex d j - repunitIndex d i)) : ∃ r, d=p^r := by
  have dd : d ∣ d^(j-i) := dvd_pow_self d (by omega)
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp (dd.trans (gap_ratio_dvd hd hij hjk h))
  exact ⟨r,hr⟩

#print axioms gap_ratio_dvd
#print axioms prime_base_forced
end GovernedDiscovery.RepunitGap
