import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! Multivariate Cartier sections preserving one residue vector modulo a base.
The product rule and rational numerator transition use the actual Mathlib
power-series multiplication, in all dimensions and over any commutative ring. -/

namespace GovernedDiscovery.MultivariateCartier
open MvPowerSeries
variable {σ R : Type*} [CommRing R]

/-- The coefficients of a section select the prescribed coordinate residues. -/
noncomputable def sectionAt (p : ℕ) (r : σ →₀ ℕ) (A : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun n => coeff (p • n+r) A

@[simp] theorem coeff_section (p : ℕ) (r n : σ →₀ ℕ) (A : MvPowerSeries σ R) :
    coeff n (sectionAt p r A)=coeff (p • n+r) A := rfl

private theorem scale_injective (p : ℕ) (hp : 0<p) :
    Function.Injective (fun n : σ →₀ ℕ => p • n) := by
  intro a b eq
  ext i
  have h := DFunLike.congr_fun eq i
  simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at h
  exact Nat.eq_of_mul_eq_mul_left hp h

private theorem extract_pair (p : ℕ) (_hp : 0<p) (r : σ →₀ ℕ)
    (hr : ∀ i, r i<p) {x b n : σ →₀ ℕ} (h : x+p • b = p • n+r) :
    ∃ a : σ →₀ ℕ, a+b=n ∧ p • a+r=x := by
  have hb : b≤n := by
    intro i
    have hx := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at hx
    have gain : p*b i < p*(n i+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      have small := hr i
      omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left gain)
  refine ⟨n-b,tsub_add_cancel_of_le hb,?_⟩
  apply add_right_cancel (b := p • b)
  rw [add_right_comm,← smul_add,tsub_add_cancel_of_le hb,h]

/-- A section commutes with multiplication by a series whose exponent
vectors are dilated by p. Primality and field assumptions are unnecessary. -/
theorem section_mul_expand (p : ℕ) (hp : p≠0) (r : σ →₀ ℕ) (hr : ∀ i, r i<p)
    (A B : MvPowerSeries σ R) :
    sectionAt p r (A*expand p hp B)=sectionAt p r A*B := by
  classical
  ext n
  rw [coeff_section,coeff_mul,coeff_mul]
  let f := fun u : (σ →₀ ℕ) × (σ →₀ ℕ) => (p • u.1+r,p • u.2)
  have finj : Function.Injective f := by
    intro x y h
    have h1 : p • x.1+r=p • y.1+r := congrArg Prod.fst h
    have h2 : p • x.2=p • y.2 := congrArg Prod.snd h
    exact Prod.ext ((scale_injective p (Nat.pos_of_ne_zero hp)) (add_right_cancel h1))
      ((scale_injective p (Nat.pos_of_ne_zero hp)) h2)
  have sub : (Finset.antidiagonal n).image f ⊆ Finset.antidiagonal (p • n+r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_antidiagonal.mpr
    change (p • v.1+r)+p • v.2=p • n+r
    rw [add_right_comm,← smul_add,Finset.mem_antidiagonal.mp hv]
  have zero (u : (σ →₀ ℕ) × (σ →₀ ℕ)) (hu : u∈Finset.antidiagonal (p • n+r))
      (outside : u∉(Finset.antidiagonal n).image f) :
      coeff u.1 A * coeff u.2 (expand p hp B)=0 := by
    by_cases bad : ∃ i, ¬p ∣ u.2 i
    · obtain ⟨i,hi⟩ := bad
      rw [coeff_expand_of_not_dvd p hp B hi,mul_zero]
    · push Not at bad
      let b := u.2.mapRange (fun x => x/p) (Nat.zero_div _)
      have he : p • b=u.2 := by
        ext i
        simpa only [b,Finsupp.smul_apply,Finsupp.mapRange_apply,nsmul_eq_mul,Nat.cast_id] using
          Nat.mul_div_cancel' (bad i)
      have eq := Finset.mem_antidiagonal.mp hu
      rw [← he] at eq
      obtain ⟨a,hab,ha⟩ := extract_pair p (Nat.pos_of_ne_zero hp) r hr eq
      exact False.elim (outside (Finset.mem_image.mpr
        ⟨(a,b),Finset.mem_antidiagonal.mpr hab,Prod.ext ha he⟩))
  rw [← Finset.sum_subset sub zero,Finset.sum_image finj.injOn]
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (coeff (p • u.1+r) A*·) (coeff_expand_smul p hp B u.2)

/-- A rational numerator update. When A has numerator T over Q^m,
the right side is the new numerator over the same denominator. -/
theorem rational_transition (p m : ℕ) (hp : p≠0) (r : σ →₀ ℕ) (hr : ∀ i, r i<p)
    (Q T A : MvPowerSeries σ R) (hA : A*Q^m = T)
    (frobenius : Q^(p*m)=expand p hp (Q^m)) :
    sectionAt p r A * Q^m = sectionAt p r (T*Q^((p-1)*m)) := by
  rw [← hA,mul_assoc,← pow_add]
  have exp_eq : m+(p-1)*m=p*m := by
    rw [Nat.add_comm,← Nat.succ_mul, show (p-1).succ=p by omega]
  rw [exp_eq,frobenius,section_mul_expand p hp r hr]

#print axioms section_mul_expand
#print axioms rational_transition
end GovernedDiscovery.MultivariateCartier
