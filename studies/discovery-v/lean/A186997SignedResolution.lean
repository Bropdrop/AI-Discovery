import A186997SignedAssembly
import A186997SignedPair

/-! Exact signed residual orders for every positive index of the actual
OEIS A186997 solution, with the three boundary indices included. -/
namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

/-- Additional order after removing the dominant term at even index 2h. -/
noncomputable def evenExcess (h : ℕ) : ℕ :=
  if h=1 ∨ h%2=0 then 1 else if h=3 then 5 else 3+v₂ (h-1)+v₂ (h+1)

/-- Both low-index exceptions, and the two-summand cancellation at all odd
h≥5, are included. -/
theorem source_signed_even_all (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4)
    (h : ℕ) (hh : 1≤h) :
    let L := (catalan (h-1):ℤ)*4*h
    let z := coeff (2*h) A+L
    z≠0 ∧ v₂ z.natAbs=v₂ L.natAbs+evenExcess h := by
  by_cases h1 : h=1
  · subst h
    dsimp only
    rw [show 2*1=2 by decide,(source_initial_signed A source).2.1]
    norm_num [evenExcess,catalan_zero]
    rw [show v₂ 8=3 from v_pow_two 3,show v₂ 4=2 from v_pow_two 2]
  by_cases he : h%2=0
  · have a:=source_signed_four A source (h/2-1)
    have id : 2*(h/2-1)+2=h := by omega
    dsimp only at a ⊢
    rw [id,show 4*(h/2-1)+4=2*h by omega] at a
    simpa [evenExcess,he] using a
  by_cases h3 : h=3
  · subst h
    dsimp only
    rw [show 2*3=6 by decide,(source_initial_signed A source).2.2]
    norm_num [evenExcess,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
    have z : v₂ (3840:ℤ).natAbs=8 := exact_dvd_valuation 8 3840 (by decide) (by decide)
    have L : v₂ (24:ℤ).natAbs=3 := exact_dvd_valuation 3 24 (by decide) (by decide)
    change v₂ (3840:ℤ).natAbs=v₂ (24:ℤ).natAbs+5
    rw [z,L]
  have big : 5≤h := by omega
  have odd : h%2=1 := by omega
  have paired:=source_tied_order h big odd
  have resolved:=source_pair_assembly A source h big odd paired
  dsimp only at resolved ⊢
  rw [evenExcess,if_neg (by tauto : ¬(h=1 ∨ h%2=0)),if_neg h3]
  simpa only [Nat.add_assoc] using resolved

/-- At h=1 the odd-index sum is two; the factor v₂(h-1) is intended
only for h≥2. -/
theorem source_signed_odd_all (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4)
    (h : ℕ) (hh : 1≤h) :
    let z := coeff (2*h-1) A+(catalan (h-1):ℤ)
    z≠0 ∧ v₂ z.natAbs=v₂ (catalan (h-1))+
      (if h=1 then 1 else 1+v₂ h+v₂ (h-1)) := by
  by_cases h1 : h=1
  · subst h
    dsimp only
    rw [show 2*1-1=1 by decide,(source_initial_signed A source).1]
    norm_num [catalan_zero,v₂]
    exact Nat.prime_two.factorization_self
  · have a:=source_signed_odd A source (h-2)
    dsimp only at a ⊢
    rw [show h-2+1=h-1 by omega,show h-2+2=h by omega,show 2*(h-2)+3=2*h-1 by omega] at a
    simpa only [if_neg h1,Nat.add_assoc] using a

/-- Source-level resolution of both signed correction laws. One unique
integer series exists and the residuals at all positive indices are nonzero. -/
theorem full_signed_corrections :
    ∃! A : PowerSeries ℤ, (A=1+X*A^3+X^2*A^4) ∧ ∀ h : ℕ, 1≤h →
      (let z:=coeff (2*h-1) A+(catalan (h-1):ℤ)
       z≠0 ∧ v₂ z.natAbs=v₂ (catalan (h-1))+
         (if h=1 then 1 else 1+v₂ h+v₂ (h-1))) ∧
      (let L := (catalan (h-1):ℤ)*4*h
       let z:=coeff (2*h) A+L
       z≠0 ∧ v₂ z.natAbs=v₂ L.natAbs+evenExcess h) :=
  ⟨series,⟨series_eq,fun h hh =>
    ⟨source_signed_odd_all series series_eq h hh,source_signed_even_all series series_eq h hh⟩⟩,
    fun A h => series_unique A h.1⟩

#print axioms source_signed_odd_all
#print axioms source_signed_even_all
#print axioms full_signed_corrections
end GovernedDiscovery.A186997.Signed
