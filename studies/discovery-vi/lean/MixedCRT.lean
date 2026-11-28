import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! Separating a composite modular support into maximal prime-power supports. -/
namespace GovernedDiscovery.MixedCRT
open PowerSeries

/-- The reduction uses the entire primary factor, including its multiplicity. -/
def primaryModulus (m p : ℕ) : ℕ := p ^ m.factorization p

def reduction (m p : ℕ) : ZMod m →+* ZMod (primaryModulus m p) :=
  ZMod.castHom (Nat.ordProj_dvd m p) _

theorem nonzero_iff_component {m : ℕ} (hm : m ≠ 0) (a : ZMod m) :
    a ≠ 0 ↔ ∃ p ∈ m.primeFactors, reduction m p a ≠ 0 := by
  let : NeZero m := ⟨hm⟩
  constructor
  · intro ha
    by_contra! hall
    have hlocal (p : ℕ) (hp : p ∈ m.primeFactors) : primaryModulus m p ∣ a.val := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc (a.val : ZMod (primaryModulus m p)) =
               reduction m p (a.val : ZMod m) := (map_natCast _ _).symm
           _ = 0 := by rw [ZMod.natCast_zmod_val, hall p hp]
    have hmdiv : m ∣ a.val := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd a.val m).mpr
      intro p k hp hpk
      cases k with
      | zero => simp
      | succ k =>
        have hpm : p ∣ m := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) hpk
        exact dvd_trans (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm).mp hpk))
          (hlocal p (hp.mem_primeFactors hpm hm))
    exact ha ((ZMod.natCast_zmod_val a).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hmdiv))
  · rintro ⟨p,_,hp⟩ h
    exact hp (by rw [h,map_zero])

theorem coeff_nonzero_iff {m : ℕ} (hm : m ≠ 0) (A : PowerSeries (ZMod m)) (n : ℕ) :
    coeff n A ≠ 0 ↔ ∃ p ∈ m.primeFactors, coeff n (map (reduction m p) A) ≠ 0 := by
  simpa only [coeff_map] using nonzero_iff_component hm (coeff n A)

/-- Finite indices supplied by a family of bounded component recognizers. -/
def exceptions (foreign : Finset ℕ) (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ) : Finset ℕ :=
  foreign.biUnion fun p => (Finset.range (cut p)).filter fun n => test p n

theorem mem_exceptions (foreign : Finset ℕ) (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ) (n : ℕ) :
    n ∈ exceptions foreign test cut ↔ ∃ p ∈ foreign, n < cut p ∧ test p n = true := by
  simp [exceptions, Finset.mem_biUnion]

/-- If an active primary factor is singled out, all other factors contribute an explicit finite set. -/
theorem support_eq_union_exceptions {m q : ℕ} (hm : m ≠ 0) (hq : q ∈ m.primeFactors)
    (A : PowerSeries (ZMod m)) (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ)
    (correct : ∀ p ∈ m.primeFactors, ∀ n,
      test p n = true ↔ coeff n (map (reduction m p) A) ≠ 0)
    (bounded : ∀ p ∈ m.primeFactors.erase q, ∀ n, test p n = true → n < cut p) (n : ℕ) :
    coeff n A ≠ 0 ↔ test q n = true ∨ n ∈ exceptions (m.primeFactors.erase q) test cut := by
  rw [coeff_nonzero_iff hm,mem_exceptions]
  constructor
  · rintro ⟨p,hp,hn⟩
    have hit := (correct p hp n).mpr hn
    by_cases h : p=q
    · exact Or.inl (h ▸ hit)
    · have hmem := Finset.mem_erase.mpr ⟨h,hp⟩
      exact Or.inr ⟨p,hmem,bounded p hmem n hit,hit⟩
  · rintro (hit|⟨p,hp,_,hit⟩)
    · exact ⟨q,hq,(correct q hq n).mp hit⟩
    · have mem := (Finset.mem_erase.mp hp).2
      exact ⟨p,mem,(correct p mem n).mp hit⟩

/-- Acceptance on exceptions can repair a missing active value, but never an extra target value. -/
theorem target_iff {m q : ℕ} (hm : m ≠ 0) (hq : q ∈ m.primeFactors)
    (A : PowerSeries (ZMod m)) (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ)
    (correct : ∀ p ∈ m.primeFactors, ∀ n,
      test p n = true ↔ coeff n (map (reduction m p) A) ≠ 0)
    (bounded : ∀ p ∈ m.primeFactors.erase q, ∀ n, test p n = true → n < cut p)
    (target : ℕ → Prop) :
    (∀ n, coeff n A ≠ 0 ↔ target n) ↔
      (∀ n ∈ exceptions (m.primeFactors.erase q) test cut, target n) ∧
      (∀ n ∉ exceptions (m.primeFactors.erase q) test cut, test q n = true ↔ target n) := by
  let F := exceptions (m.primeFactors.erase q) test cut
  have h n := support_eq_union_exceptions hm hq A test cut correct bounded n
  constructor
  · intro ht
    refine ⟨fun n hn => (ht n).mp ((h n).mpr (Or.inr hn)),?_⟩
    intro n hn
    simpa only [hn,or_false] using ((h n).symm.trans (ht n))
  · rintro ⟨hf,ha⟩ n
    by_cases hn : n ∈ F
    · exact ⟨fun _ => hf n hn, fun _ => (h n).mpr (Or.inr hn)⟩
    · exact (h n).trans ((or_iff_left hn).trans (ha n hn))

/-- When every primary support is bounded, the entire composite support is explicitly finite. -/
theorem support_all_bounded {m : ℕ} (hm : m ≠ 0) (A : PowerSeries (ZMod m))
    (test : ℕ → ℕ → Bool) (cut : ℕ → ℕ)
    (correct : ∀ p ∈ m.primeFactors, ∀ n,
      test p n = true ↔ coeff n (map (reduction m p) A) ≠ 0)
    (bounded : ∀ p ∈ m.primeFactors, ∀ n, test p n = true → n < cut p) (n : ℕ) :
    coeff n A ≠ 0 ↔ n ∈ exceptions m.primeFactors test cut := by
  rw [coeff_nonzero_iff hm,mem_exceptions]
  constructor
  · rintro ⟨p,hp,h⟩
    have hit := (correct p hp n).mpr h
    exact ⟨p,hp,bounded p hp n hit,hit⟩
  · rintro ⟨p,hp,_,h⟩
    exact ⟨p,hp,(correct p hp n).mp h⟩

#print axioms coeff_nonzero_iff
#print axioms target_iff
#print axioms support_all_bounded
end GovernedDiscovery.MixedCRT
