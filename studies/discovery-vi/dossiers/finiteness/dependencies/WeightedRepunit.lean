import CompositeSupport
import PrescribedCorrection
import Mathlib.Data.Nat.Factorization.Basic

/-! Exact repunit support for weighted powers over arbitrary integer moduli. -/
namespace GovernedDiscovery.WeightedRepunit
open PowerSeries GeneralizedParity

private theorem length_bound (d k : ℕ) (hd : 0 < d) : k ≤ repunitIndex d k := by
  induction k with
  | zero => simp [repunitIndex]
  | succ k ih =>
    rw [repunitIndex]
    have := Nat.le_mul_of_pos_left (repunitIndex d k) hd
    omega

private theorem within_gap (d j : ℕ) (hj : 0 < j) (hjd : j < d) :
    ¬ ∃ k, j+1 = repunitIndex d k := by
  intro h
  have dv := ((index_succ_iff (by omega : 0 < d) j).mp h).1
  exact (Nat.not_le_of_lt hjd) (Nat.le_of_dvd hj dv)

private noncomputable def reduced (m : ℕ) (A : PowerSeries ℕ) :=
  PowerSeries.map (Nat.castRingHom (ZMod m)) A

private theorem reduced_eq (m d : ℕ) (A : PowerSeries ℕ) (hA : A=1+X*A^d) :
    reduced m A = 1+X*(reduced m A)^d := by
  simpa [reduced] using congrArg (PowerSeries.map (Nat.castRingHom (ZMod m))) hA

private theorem reduced_zero (m n : ℕ) (A : PowerSeries ℕ) :
    coeff n (reduced m A) = 0 ↔ m ∣ coeff n A := by
  simpa [reduced] using ZMod.natCast_eq_zero_iff (coeff n A) m

/-- Classification solely in terms of the ordinary nonzero support. Nonunit weights allow
composite moduli: the secondary component divides the square of the weight. -/
theorem weighted_support_iff (m d t : ℕ) (hm : 1<m) (hd : 1<d)
    (A : PowerSeries ℕ) (hA : A=1+X*A^d) :
    (∀ n, (¬m ∣ t^n * coeff n A) ↔ ∃ k, n = repunitIndex d k) ↔
    ∃ p u r : ℕ, p.Prime ∧ m=p*u ∧ ¬p∣t ∧ u∣t^2 ∧ d=p^r := by
  constructor
  · intro supp
    have nz (k : ℕ) := (supp (repunitIndex d k)).mpr ⟨k,rfl⟩
    have tn : t ≠ 0 := by
      intro z
      have h := nz 1
      simp [repunitIndex,z] at h
    have prime_exists : ∃ p, p.Prime ∧ p∣m ∧ ¬p∣t := by
      by_contra! fail
      have sub : m.primeFactors ⊆ t.primeFactors := by
        intro p mem
        obtain ⟨hp,hpm,_⟩ := Nat.mem_primeFactors.mp mem
        exact Nat.mem_primeFactors.mpr ⟨hp, fail p hp hpm, tn⟩
      have dv := (Nat.dvd_pow_self_iff (by omega : m ≠ 0) tn).mpr sub
      exact nz m (dvd_mul_of_dvd_left (dv.trans (pow_dvd_pow t (length_bound d m (by omega)))) _)
    obtain ⟨p,hp,hpm,hpt⟩ := prime_exists
    have restrict (q : ℕ) (hq : 1<q) (qm : q∣m) (qt : q.Coprime t) :
        q.Prime ∧ ∃ r : ℕ, d=q^r := by
      apply (gap_iff_prime_power q d hq hd (reduced q A) (reduced_eq q d A hA)).mp
      intro j hj hjd
      apply (reduced_zero q _ A).mpr
      have gone := mt (supp (j+1)).mp (within_gap d j hj hjd)
      exact (qt.pow_right _).dvd_of_dvd_mul_left (qm.trans (not_not.mp gone))
    have cp := hp.coprime_iff_not_dvd.mpr hpt
    obtain ⟨r,hr⟩ := (restrict p hp.one_lt hpm cp).2
    obtain ⟨u,hu⟩ := hpm
    have pu : ¬p∣u := by
      intro dv
      have sq : p^2∣m := by simpa [hu,pow_two] using (Nat.mul_dvd_mul_left p dv)
      exact (Nat.Prime.not_prime_pow (by decide : 2≤2))
        (restrict (p^2) (one_lt_pow₀ hp.one_lt (by decide)) sq (cp.pow_left 2)).1
    have b2 : coeff 2 A = d := by
      simpa using gap_successor d 1 A hA (fun n hn hn' => by omega)
    have m2 : m∣t^2*d := by
      have h := not_not.mp (mt (supp 2).mp (within_gap d 1 (by decide) hd))
      rwa [b2] at h
    have ud : u.Coprime d := hr ▸ (hp.coprime_iff_not_dvd.mpr pu).symm.pow_right r
    exact ⟨p,u,r,hp,hu,hpt,ud.dvd_of_dvd_mul_right ((hu ▸ Nat.dvd_mul_left u p).trans m2),hr⟩
  · rintro ⟨p,u,r,hp,hm',pt,ut,dp⟩ n
    have ps := (composite_support_iff p d hp.one_lt hd (reduced p A) (reduced_eq p d A hA)).mpr
      ⟨hp,r,dp⟩ n
    rw [ne_eq, reduced_zero] at ps
    constructor
    · intro nonzero
      by_contra off
      have n2 : 2 ≤ n := by
        by_contra! lt
        interval_cases n
        · exact off ⟨0,rfl⟩
        · exact off ⟨1,by simp [repunitIndex]⟩
      have pa := not_not.mp (mt ps.mp off)
      have un := ut.trans (pow_dvd_pow t n2)
      exact nonzero (by simpa [hm', mul_comm] using Nat.mul_dvd_mul un pa)
    · intro on dv
      have dvd := (show p∣m by rw [hm']; exact Nat.dvd_mul_right _ _).trans dv
      exact (ps.mpr on) ((hp.coprime_iff_not_dvd.mpr pt).pow_right n |>.dvd_of_dvd_mul_left dvd)

private theorem step {R : Type*} [CommSemiring R] (d : ℕ) (t : R) (B : PowerSeries R)
    (source : B=1+C t*X*B^d) (n : ℕ) : coeff (n+1) B=t*coeff n (B^d) := by
  simpa [mul_assoc,coeff_one,coeff_C_mul,coeff_succ_X_mul] using congrArg (coeff (n+1)) source

private theorem weighted_unique {R : Type*} [CommSemiring R] (d : ℕ) (t : R)
    (B D : PowerSeries R) (hB : B=1+C t*X*B^d) (hD : D=1+C t*X*D^d) : B=D := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have b : constantCoeff B=1 := by simpa using congrArg constantCoeff hB
      have c : constantCoeff D=1 := by simpa using congrArg constantCoeff hD
      simpa only [coeff_zero_eq_constantCoeff] using b.trans c.symm
    | succ n =>
      rw [step d t B hB,step d t D hD,PowerSeries.coeff_pow,PowerSeries.coeff_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.prod_congr rfl
      intro i hi
      apply ih
      apply Nat.lt_succ_of_le
      rw [← (Finset.mem_finsuppAntidiag.mp hv).1]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) hi

private theorem rescaled_eq (m d t : ℕ) (A : PowerSeries ℕ) (hA : A=1+X*A^d) :
    let D := rescale (t : ZMod m) (reduced m A)
    D=1+C (t : ZMod m)*X*D^d := by
  simpa only [map_add,map_one,map_mul,map_pow,rescale_X] using
    congrArg (rescale (t : ZMod m)) (reduced_eq m d A hA)

/-- A solution of the weighted equation exists for every modulus and weight. -/
theorem exists_unique_weighted (m d t : ℕ) :
    ∃! B : PowerSeries (ZMod m), B=1+C (t : ZMod m)*X*B^d := by
  obtain ⟨A, hA, _⟩ := existsUnique_with_offset (R:=ℕ) d 0
  have eq := rescaled_eq m d t A (by simpa using hA)
  exact ⟨_,eq,fun B h => weighted_unique d _ B _ h eq⟩

/-- Equality of support for the original weighted equation in Z/mZ, with both directions.
Every ring element can be used as a weight by taking its natural representative. -/
theorem source_support_iff (m d t : ℕ) (hm : 1<m) (hd : 1<d) (B : PowerSeries (ZMod m))
    (hB : B = 1 + C (t : ZMod m)*X*B^d) :
    (∀ n, coeff n B ≠ 0 ↔ ∃ k, n=repunitIndex d k) ↔
      ∃ p u r : ℕ, p.Prime ∧ m=p*u ∧ ¬p∣t ∧ u∣t^2 ∧ d=p^r := by
  obtain ⟨A, h, _⟩ := existsUnique_with_offset (R:=ℕ) d 0
  have hA : A=1+X*A^d := by simpa using h
  rw [weighted_unique d _ B _ hB (rescaled_eq m d t A hA)]
  simpa only [coeff_rescale,reduced,coeff_map,Nat.coe_castRingHom,← Nat.cast_pow,
    ← Nat.cast_mul,ne_eq,ZMod.natCast_eq_zero_iff] using weighted_support_iff m d t hm hd A hA

/-- A nonprime modulus really can exhibit exact repunit support with a nonunit weight. -/
theorem composite_twelve_example (B : PowerSeries (ZMod 12))
    (h : B = 1+C (2 : ZMod 12)*X*B^3) :
    ∀ n, coeff n B ≠ 0 ↔ ∃ k, n=repunitIndex 3 k := by
  exact (source_support_iff 12 3 2 (by decide) (by decide) B h).mpr
    ⟨3,4,1,by decide, rfl, by decide, by decide, by decide⟩

#print axioms source_support_iff
#print axioms exists_unique_weighted
#print axioms composite_twelve_example

#print axioms weighted_support_iff
end GovernedDiscovery.WeightedRepunit
