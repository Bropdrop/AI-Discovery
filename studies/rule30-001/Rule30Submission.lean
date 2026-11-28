import Rule30PrizeKit
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.LaurentSeries
import Ruliology.CellularAutomata.Rule30MaskedJen
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30CenterRuns

/-! Finite-window obstructions for the single seed and an algebraic sufficient condition for Problem 1. -/
namespace Rule30Submission

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize Rule30MaskedJen

/-- Exact translation of Wolfram's Problem 1 into witnesses at arbitrary late times. -/
theorem official_witness_form : Problem1 ↔
    ∀ P : Nat, 0 < P → ∀ T : Nat, ∃ t, T ≤ t ∧ center (t+P) ≠ center t := by
  constructor
  · intro h P hp T
    apply Classical.byContradiction
    intro noWitness
    exact h ⟨T, P, hp, fun t ht => Classical.byContradiction fun ne => noWitness ⟨t, ht, ne⟩⟩
  · intro h ⟨T, P, hp, per⟩
    obtain ⟨t, ht, differs⟩ := h P hp T
    exact differs (per t ht)

/-- Backward comparison; the bit at the later time is white at the center. -/
def WhiteMismatch (P s : Nat) : Prop :=
  center s = false ∧ cell s 1 ≠ cell (s - P) 1

/-- Equal windows in both observables reconstruct a white cell at the earlier
time and a black cell at the later time at the same absolute position. -/
theorem black_diagonal_window {P n j : Nat} (hjn : j < P) (hpn : P ≤ n)
    (hb : Rule30Diagonals.D j n = true) :
    (∃ s, n ≤ s ∧ s ≤ 2*n-j ∧ center s ≠ center (s-P)) ∨
    (∃ s, n ≤ s ∧ s < 2*n-j ∧ WhiteMismatch P s) := by
  apply Classical.byContradiction
  intro hn
  have same (a : Nat) (ha : a ≤ n-j) : cell (n-P+a) 0 = cell (n+a) 0 := by
    apply Eq.symm
    rw [show n-P+a = n+a-P by omega]
    exact Classical.byContradiction fun ne => hn (.inl ⟨n+a, by omega, by omega, ne⟩)
  have mask (a : Nat) (ha : a < n-j) : orCol 0 (n-P+a) = orCol 0 (n+a) := by
    unfold orCol
    rw [same a (by omega)]
    cases hw : cell (n+a) 0 with
    | true => rfl
    | false =>
      have hr : cell (n+a) 1 = cell (n+a-P) 1 :=
        Classical.byContradiction fun ne => hn (.inr ⟨n+a, by omega, by omega, hw, ne⟩)
      simp only [Bool.false_or, Int.zero_add]
      rw [hr, show n+a-P = n-P+a by omega]
  have eq := (determine (i := 0) (n-j) same mask (n-j) 0 (by omega)).1
  simp only [Nat.add_zero] at eq
  have outside := cell_eq_false_of_lt (n-P) (0 - ((n-j : Nat) : Int)) (by omega)
  unfold Rule30Diagonals.D at hb
  rw [outside, show (0 : Int) - ((n-j : Nat) : Int) = (j : Int) - n by omega, hb] at eq
  contradiction

/-- Uniform additive savings for all sufficiently large lags; no period hypothesis. -/
theorem arbitrary_window_saving (K : Nat) :
    ∃ J N : Nat, K < J ∧ ∀ P n : Nat, J < P → P ≤ n → N ≤ n →
      ∃ s, n ≤ s ∧ s + K < 2*n ∧
        (center s ≠ center (s-P) ∨ WhiteMismatch P s) := by
  obtain ⟨J, hj, N, black⟩ := Rule30LeftUnbounded.D_infinitely_many_black K
  refine ⟨J, N, hj, ?_⟩
  intro P n hp hpn hn
  rcases black_diagonal_window hp hpn (black n hn) with
    ⟨s, lo, hi, h⟩ | ⟨s, lo, hi, h⟩
  · exact ⟨s, lo, by omega, .inl h⟩
  · exact ⟨s, lo, by omega, .inr h⟩

/-- Endpoint improvement of the kit's doubling window using left diagonal one. -/
theorem interior_mismatch {T P : Nat} (hp : 0 < P)
    (hc : ∀ t, T ≤ t → center (t + P) = center t) (n : Nat) (hn : T + P ≤ n) :
    ∃ s, n ≤ s ∧ s + 1 < 2*n ∧ WhiteMismatch P s := by
  have hp2 : 2 ≤ P := by
    apply Classical.byContradiction
    intro h
    have e : P = 1 := by omega
    exact center_not_eventually_period_one ⟨T, e ▸ hc⟩
  have black := Rule30Diagonals.D_one (n-1)
  rw [show n - 1 + 1 = n by omega] at black
  rcases black_diagonal_window (j := 1) (by omega : 1 < P) (by omega : P ≤ n) black with
    ⟨s, lo, _, ne⟩ | ⟨s, lo, hi, hs⟩
  · have h := hc (s-P) (by omega)
    rw [show s - P + P = s by omega] at h
    exact (ne h).elim
  · exact ⟨s, lo, by omega, hs⟩

/-- The repunit recurrence used in AI-Discovery v0.4.0-rc.1. -/
def repunit (d : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 1 + d * repunit d k

theorem repunit_strict {d : Nat} (hd : 2 ≤ d) (k : Nat) :
    repunit d k < repunit d (k+1) := by
  have h := Nat.mul_le_mul_right (repunit d k) hd
  simp only [repunit]
  omega

/-- For every late repunit gap, a white-phase mismatch occurs strictly inside the gap. -/
theorem mismatch_between_repunits {T P d : Nat} (hp : 0 < P) (hd : 2 ≤ d)
    (hc : ∀ t, T ≤ t → center (t + P) = center t) (k : Nat)
    (hk : T + P ≤ repunit d k + 1) :
    ∃ s, repunit d k < s ∧ s < repunit d (k+1) ∧ WhiteMismatch P s := by
  obtain ⟨s, hlo, hhi, hs⟩ := interior_mismatch hp hc _ hk
  have h := Nat.mul_le_mul_right (repunit d k) hd
  exact ⟨s, by omega, by simp only [repunit]; omega, hs⟩

/-- The actual normalized center has a nonzero coefficient strictly inside each late repunit gap.
Its exponent is t+1 since normalizedCenter starts at degree one. -/
theorem center_black_between_repunits {d : Nat} (hd : 2 ≤ d) (k : Nat)
    (hk : 2 ≤ repunit d k) :
    ∃ t, repunit d k < t ∧ t+1 < repunit d (k+1) ∧ center t = true := by
  obtain ⟨t, lo, hi, bit⟩ := Rule30CenterRuns.exists_black_three (repunit d k + 1) (by omega)
  have h := Nat.mul_le_mul_right (repunit d k) hd
  exact ⟨t, by omega, by simp only [repunit]; omega, bit⟩

/-- Any hypothetical center period has arbitrarily late white mismatches off the entire repunit set. -/
theorem cofinal_off_repunit {T P d : Nat} (hp : 0 < P) (hd : 2 ≤ d)
    (hc : ∀ t, T ≤ t → center (t + P) = center t) (N : Nat) :
    ∃ s, N ≤ s ∧ WhiteMismatch P s ∧ ∀ j, s ≠ repunit d j := by
  have step := repunit_strict hd
  have mono : ∀ a b, a ≤ b → repunit d a ≤ repunit d b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (step _))
  have grows : ∀ k, k ≤ repunit d k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := step k; omega
  let k := N + T + P
  have hk := grows k
  obtain ⟨s, lo, hi, hs⟩ := mismatch_between_repunits hp hd hc k (by dsimp [k] at *; omega)
  refine ⟨s, by dsimp [k] at *; omega, hs, ?_⟩
  intro j
  by_cases hj : j ≤ k
  · have := mono j k hj; omega
  · have := mono (k+1) j (by omega); omega

open Rule30Equivalents.PowerSeriesF2 Polynomial IntermediateField
open scoped Polynomial

private abbrev F := ZMod 2
private abbrev PS := PowerSeries F
private abbrev RF := RatFunc F
private abbrev LS := LaurentSeries F

/-- Shifting the center sequence gives a zero constant term and linear coefficient one. -/
noncomputable def normalizedCenter : PowerSeries (ZMod 2) :=
  PowerSeries.X * series center

private theorem initial_coefficients :
    PowerSeries.coeff 1 normalizedCenter = 1 ∧
    PowerSeries.coeff 2 normalizedCenter = 1 ∧
    PowerSeries.coeff 3 normalizedCenter = 0 := by
  simp only [normalizedCenter, PowerSeries.coeff_succ_X_mul, coeff_series]
  decide

private theorem no_linear_fraction (a b : F[X]) (hb : b ≠ 0)
    (ha1 : a.natDegree ≤ 1) (hb1 : b.natDegree ≤ 1) :
    (b : PS) * normalizedCenter ≠ (a : PS) := by
  intro h
  obtain ⟨v,u,hbvu⟩ := exists_eq_X_add_C_of_natDegree_le_one hb1
  have hvu := hb
  rw [hbvu, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X,
    Polynomial.coe_C, Polynomial.coe_C, add_mul, mul_assoc] at h
  have second := congrArg (PowerSeries.coeff 2) h
  have third := congrArg (PowerSeries.coeff 3) h
  obtain ⟨h1,h2,h3⟩ := initial_coefficients
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt (show a.natDegree < 2 by omega),
    coeff_eq_zero_of_natDegree_lt (show a.natDegree < 3 by omega), h1, h2, h3,
    mul_one, mul_zero, add_zero] at second third
  simp [third] at second
  simp [hbvu, third, second] at hvu

private noncomputable abbrev powerEmbed : PS →+* LS := HahnSeries.ofPowerSeries ℤ F

private noncomputable def ratEmbed : RF →+* LS :=
  IsFractionRing.lift (g := powerEmbed.comp Polynomial.coeToPowerSeries.ringHom)
    (HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F))

private theorem ratEmbed_poly (p : F[X]) :
    ratEmbed (algebraMap F[X] RF p) = powerEmbed (p : PS) :=
  IsFractionRing.lift_algebraMap _ _

private theorem rat_representation (ep : Rule30Jen.EventuallyPeriodic center) :
    ∃ f : RF, ratEmbed f = powerEmbed normalizedCenter := by
  obtain ⟨a,b,hb,h⟩ := (eventuallyPeriodic_iff_rational center).mp ep
  let f : RF := (algebraMap F[X] RF (X*a)) / (algebraMap F[X] RF b)
  refine ⟨f, ?_⟩
  have scaled : (b : PS) * normalizedCenter = ((X*a : F[X]) : PS) := by
    rw [normalizedCenter, Polynomial.coe_mul, Polynomial.coe_X, mul_left_comm, h]
  change ratEmbed (_ / _) = _
  rw [map_div₀, div_eq_iff ((_root_.map_ne_zero ratEmbed).2 (RatFunc.algebraMap_ne_zero hb)),
    ratEmbed_poly, ratEmbed_poly, ← map_mul, mul_comm normalizedCenter, scaled]

private theorem proper_center_field {f : RF} (hf : ratEmbed f = powerEmbed normalizedCenter) :
    adjoin F {f} ≠ ⊤ := by
  intro top
  have rank := f.finrank_eq_max_natDegree
  rw [top, IntermediateField.finrank_top] at rank
  have hn : f.num.natDegree ≤ 1 := rank ▸ le_max_left _ _
  have hd : f.denom.natDegree ≤ 1 := rank ▸ le_max_right _ _
  apply no_linear_fraction f.num f.denom f.denom_ne_zero hn hd
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change powerEmbed ((f.denom : PS) * normalizedCenter) = powerEmbed (f.num : PS)
  rw [map_mul, ← hf, ← ratEmbed_poly, ← ratEmbed_poly, ← map_mul]
  apply congrArg ratEmbed
  rw [mul_comm]
  exact ((div_eq_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).mp f.num_div_denom).symm

/-- A rational expression recovering X from the shifted center series suffices for Problem 1. -/
theorem problem1_of_rational_inverse (A B : Polynomial (ZMod 2))
    (hb : aeval normalizedCenter B ≠ 0)
    (h : aeval normalizedCenter A = PowerSeries.X * aeval normalizedCenter B) :
    Problem1 := by
  intro ep
  obtain ⟨f, hf⟩ := rat_representation ep
  have compat (p : F[X]) : ratEmbed (aeval f p) = powerEmbed (aeval normalizedCenter p) := by
    simp only [aeval_def, hom_eval₂, hf]
    rw [RingHom.ext_zmod (ratEmbed.comp (algebraMap F RF)) (powerEmbed.comp (algebraMap F PS))]
  have hX : ratEmbed RatFunc.X = powerEmbed PowerSeries.X := by
    rw [← RatFunc.algebraMap_X, ratEmbed_poly, Polynomial.coe_X]
  have right_ne : aeval f B ≠ 0 := by
    intro hz
    apply hb
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change powerEmbed (aeval normalizedCenter B) = powerEmbed 0
    rw [← compat, hz, map_zero, map_zero]
  have eq : aeval f A = RatFunc.X * aeval f B := by
    apply ratEmbed.injective
    rw [map_mul, compat, compat, hX, h, map_mul]
  have inField (p : F[X]) : aeval f p ∈ adjoin F {f} := by
    let g : adjoin F {f} := ⟨f, subset_adjoin F {f} (by simp)⟩
    have eqg := aeval_algHom_apply (adjoin F {f}).val g p
    change aeval ((adjoin F {f}).val g) p ∈ _
    rw [eqg]
    exact (aeval g p).property
  have mem : (RatFunc.X : RF) ∈ adjoin F {f} := by
    rw [← (div_eq_iff right_ne).2 eq]
    exact (adjoin F {f}).div_mem (inField A) (inField B)
  exact proper_center_field hf (top_unique (RatFunc.adjoin_X (K := F) ▸ adjoin_simple_le_iff.mpr mem))

/-- A global polynomial driver in the release's source class would settle Problem 1. -/
theorem problem1_of_polynomial_driver (P : Polynomial (ZMod 2))
    (driver : normalizedCenter = PowerSeries.X * aeval normalizedCenter P) : Problem1 := by
  apply problem1_of_rational_inverse X P
  · intro hz
    have hs := driver.trans (by rw [hz, mul_zero])
    have h1 := initial_coefficients.1
    rw [hs, map_zero] at h1
    exact zero_ne_one h1
  · simpa using driver

/-- Finite agreement with a polynomial driver is always possible, at every precision. -/
theorem every_prefix_has_driver (n : Nat) :
    ∃ P : Polynomial (ZMod 2), P.natDegree ≤ n ∧
      ∀ i < n, PowerSeries.coeff i (aeval normalizedCenter P) =
        PowerSeries.coeff i (series center) := by
  induction n with
  | zero => exact ⟨0, by simp, by omega⟩
  | succ n ih =>
    obtain ⟨P, hdeg, agree⟩ := ih
    let delta := PowerSeries.coeff n (series center) - PowerSeries.coeff n (aeval normalizedCenter P)
    refine ⟨P + monomial n delta,
      (natDegree_add_le _ _).trans (by have := natDegree_monomial_le (m := n) delta; omega), ?_⟩
    intro i hi
    rw [map_add, aeval_monomial, PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      map_add, PowerSeries.coeff_C_mul]
    have shift : normalizedCenter ^ n = (series center) ^ n * PowerSeries.X ^ n := by
      rw [normalizedCenter, mul_comm, mul_pow]
    rw [shift, PowerSeries.coeff_mul_X_pow']
    by_cases hlt : i < n
    · simp [Nat.not_le_of_gt hlt, agree i hlt]
    · have eq : i = n := by omega
      subst i
      have initial : PowerSeries.constantCoeff (series center) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        rw [coeff_series]
        decide
      simp [PowerSeries.coeff_zero_eq_constantCoeff, initial, delta]


/-- XOR of an interval of n cells, in increasing spatial order. -/
def intervalParity (f : Int → Bool) (a : Int) : Nat → Bool
  | 0 => false
  | n+1 => xor (intervalParity f a n) (f (a+n))

private theorem append_parities (A B x y : Bool) :
    xor (xor A x) (xor B y) = xor (xor A B) (xor x y) := by
  cases A <;> cases B <;> cases x <;> cases y <;> rfl

private theorem flux_start (l c r : Bool) :
    rule l c r = xor (xor l c) ((!c) && r) := by
  cases l <;> cases c <;> cases r <;> rfl

private theorem flux_extend (L a b c : Bool) :
    xor (xor L ((!a) && b)) (xor (rule a b c) (a && !b)) =
      xor L ((!b) && c) := by
  cases L <;> cases a <;> cases b <;> cases c <;> rfl

/-- The parity of tomorrow's interval and today's internal run ends differs
from the right white-to-black bond by exactly the two left boundary bits. -/
theorem interval_flux (t : Nat) (a : Int) (n : Nat) :
    xor (intervalParity (cell (t+1)) a (n+1))
        (intervalParity (fun i => cell t i && !cell t (i+1)) a n) =
      xor (xor (cell t (a-1)) (cell t a)) ((!cell t (a+n)) && cell t (a+n+1)) := by
  induction n with
  | zero => simpa [intervalParity, cell] using flux_start (cell t (a-1)) (cell t a) (cell t (a+1))
  | succ n ih =>
    change xor (xor (intervalParity (cell (t+1)) a (n+1)) (cell (t+1) (a+(n+1:Nat))))
      (xor (intervalParity _ a n) (cell t (a+n) && !cell t (a+n+1))) = _
    rw [append_parities, ih]
    simp only [Nat.cast_add, Nat.cast_one, ← Int.add_assoc]
    change xor _ (xor (rule (cell t (a+n+1-1)) (cell t (a+n+1)) (cell t (a+n+1+1))) _) = _
    rw [show a+(n:Int)+1-1 = a+n by omega]
    exact flux_extend _ _ _ _

/-- Uses only sites at or to the left of the origin at times t and t+1. -/
def leftParity (t : Nat) : Bool :=
  let a : Int := -(t:Int)-1
  xor (intervalParity (cell (t+1)) a (t+2))
      (intervalParity (fun i => cell t i && !cell t (i+1)) a (t+1))

/-- Exact half-line balance for the official single seed and every time. -/
theorem left_parity_eq_masked_right (t : Nat) :
    leftParity t = ((!center t) && cell t 1) := by
  unfold leftParity
  have h := interval_flux t (-(t:Int)-1) (t+1)
  rw [cell_eq_false_of_lt t _ (by omega : -(t:Int)-1-1 < -(t:Int)),
    cell_eq_false_of_lt t _ (by omega : -(t:Int)-1 < -(t:Int)),
    show -(t:Int)-1+((t+1:Nat):Int) = 0 by omega] at h
  simpa [center] using h

/-- Every sufficiently late repunit gap carries a discrepancy in an observable
calculated entirely on the left, if the center has period P. -/
theorem left_parity_between_repunits {T P d : Nat} (hp : 0 < P) (hd : 2 ≤ d)
    (hc : ∀ t, T ≤ t → center (t+P) = center t) (k : Nat)
    (hk : T + P ≤ repunit d k + 1) :
    ∃ s, repunit d k < s ∧ s < repunit d (k+1) ∧ leftParity s ≠ leftParity (s-P) := by
  obtain ⟨s,lo,hi,hw,ne⟩ := mismatch_between_repunits hp hd hc k hk
  have eq := hc (s-P) (by omega)
  rw [show s-P+P=s by omega] at eq
  refine ⟨s, lo, hi, ?_⟩
  simpa only [left_parity_eq_masked_right, ← eq, hw, Bool.not_false, Bool.true_and] using ne

/-- At each finite degree, one finite prefix separates all admissible numerator/denominator pairs. -/
def Separates (readPoly : Polynomial (ZMod 2) → PowerSeries (ZMod 2))
    (target : PowerSeries (ZMod 2)) (d N : Nat) : Prop :=
  ∀ a b : Polynomial.degreeLT (ZMod 2) (d+1), readPoly b.val ≠ 0 →
    ∃ i < N, PowerSeries.coeff i (readPoly a.val) ≠ PowerSeries.coeff i (target * readPoly b.val)

/-- Exact degree-unbounded criterion. The prefix length may depend on the degree. -/
theorem no_relation_iff_separates (readPoly : Polynomial (ZMod 2) → PowerSeries (ZMod 2))
    (target : PowerSeries (ZMod 2)) :
    (¬ ∃ A B, readPoly B ≠ 0 ∧ readPoly A = target * readPoly B) ↔
      ∀ d, ∃ N, Separates readPoly target d N := by
  classical
  constructor
  · intro noRel d
    let M := Polynomial.degreeLT (ZMod 2) (d+1)
    let _ : Fintype M := Fintype.ofEquiv _ (Polynomial.degreeLTEquiv (ZMod 2) (d+1)).toEquiv.symm
    have witness (q : M × M) : ∃ n, readPoly q.2.val ≠ 0 →
        PowerSeries.coeff n (readPoly q.1.val) ≠
        PowerSeries.coeff n (target * readPoly q.2.val) := by
      by_cases hb : readPoly q.2.val = 0
      · exact ⟨0, fun h => (h hb).elim⟩
      · have ne : readPoly q.1.val ≠ target * readPoly q.2.val :=
          fun h => noRel ⟨_, _, hb, h⟩
        have diff : ∃ i, PowerSeries.coeff i (readPoly q.1.val) ≠
            PowerSeries.coeff i (target * readPoly q.2.val) := by
          by_contra! same
          exact ne (PowerSeries.ext same)
        obtain ⟨i, hi⟩ := diff
        exact ⟨i, fun _ => hi⟩
    choose index separates using witness
    refine ⟨Finset.univ.sup index + 1, ?_⟩
    intro a b hb
    exact ⟨index (a,b), Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ (a,b))), separates (a,b) hb⟩
  · intro allDegrees ⟨A,B,hb,eq⟩
    let d := max A.natDegree B.natDegree
    have mem (p : Polynomial (ZMod 2)) (hp : p.natDegree ≤ d) : p ∈ Polynomial.degreeLT _ (d+1) :=
      Polynomial.mem_degreeLT.mpr <| (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast (show p.natDegree < d+1 by omega))
    obtain ⟨N, h⟩ := allDegrees d
    obtain ⟨i, _, differs⟩ := h ⟨A,mem _ (le_max_left _ _)⟩ ⟨B,mem _ (le_max_right _ _)⟩ hb
    exact differs (congrArg (PowerSeries.coeff i) eq)

/-- The forward separation criterion, over every degree, is exactly the prize statement. -/
theorem problem1_iff_forward_separation : Problem1 ↔ ∀ d, ∃ N,
    Separates (fun p => (p : PowerSeries (ZMod 2))) (series center) d N := by
  rw [← no_relation_iff_separates, problem1_iff_series_not_rational]
  apply not_congr
  constructor
  · rintro ⟨A,B,hb,eq⟩
    exact ⟨A,B,fun h => hb (Polynomial.coe_injective _ (h.trans Polynomial.coe_zero.symm)),
      (mul_comm _ _).trans eq |>.symm⟩
  · rintro ⟨A,B,hb,eq⟩
    exact ⟨A,B,fun h => hb (h ▸ Polynomial.coe_zero), (mul_comm _ _).trans eq.symm⟩

/-- The inverse orientation tests a different proposition at every degree. -/
theorem no_inverse_iff_inverse_separation :
    (¬ ∃ A B : Polynomial (ZMod 2), aeval normalizedCenter B ≠ 0 ∧
      aeval normalizedCenter A = PowerSeries.X * aeval normalizedCenter B) ↔
    ∀ d, ∃ N, Separates (aeval normalizedCenter) PowerSeries.X d N :=
  no_relation_iff_separates _ _

/-- No quotient of two d-th powers recovers X, for any d ≥ 2.
The underlying polynomials have unrestricted degrees. -/
theorem no_power_quotient_inverse (A B : Polynomial (ZMod 2)) (d : Nat) (hd : 2 ≤ d)
    (hb : aeval normalizedCenter B ≠ 0) :
    aeval normalizedCenter (A^d) ≠ PowerSeries.X * aeval normalizedCenter (B^d) := by
  intro h
  rw [map_pow, map_pow] at h
  let a := aeval normalizedCenter A
  let b := aeval normalizedCenter B
  change a^d = PowerSeries.X * b^d at h
  have ha : a ≠ 0 := by
    intro z
    rw [z, zero_pow (by omega : d ≠ 0)] at h
    exact (mul_ne_zero PowerSeries.X_ne_zero (pow_ne_zero d hb)) h.symm
  have ord := congrArg PowerSeries.order h
  rw [PowerSeries.order_mul, PowerSeries.order_X, PowerSeries.order_pow, PowerSeries.order_pow,
    nsmul_eq_mul, nsmul_eq_mul] at ord
  lift a.order to ℕ using (PowerSeries.order_eq_top.not.mpr ha) with m hm
  lift b.order to ℕ using (PowerSeries.order_eq_top.not.mpr hb) with n hn
  have eq : d*m = 1+d*n := by exact_mod_cast ord
  have dvd : d ∣ 1+d*n := eq ▸ dvd_mul_right d m
  have one : d ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right d n)).2 dvd
  have := Nat.le_of_dvd (by decide : 0 < 1) one
  omega


/-- Every precision of the normalized center admits a completion transcendental over F₂[x].
Such completions serve as tests of implications deduced solely from finite observations. -/
theorem transcendental_completion (N : Nat) :
    ∃ V : PowerSeries (ZMod 2),
      (∀ i < N, PowerSeries.coeff i V = PowerSeries.coeff i normalizedCenter) ∧
      ¬ IsAlgebraic (Polynomial (ZMod 2)) V := by
  classical
  let K := ZMod 2
  let A := PowerSeries K
  let _ : Countable (Polynomial K) :=
    (show Function.Injective (fun p : Polynomial K => p.toFinsupp) from
      fun _ _ h => Polynomial.toFinsupp_injective h).countable
  let _ : Module.IsTorsionFree (Polynomial K) A :=
    (show Function.Injective (algebraMap (Polynomial K) A) from Polynomial.coe_injective K) |>
      Module.isTorsionFree_iff_algebraMap_injective.mpr
  let family (w : Set Nat) : A := normalizedCenter +
    PowerSeries.mk (fun n => if n ∈ w then (1:K) else 0) * PowerSeries.X^N
  have inj : Function.Injective family := by
    intro v w eq
    have equal := (mul_left_inj' (pow_ne_zero N PowerSeries.X_ne_zero)).mp (add_left_cancel eq)
    ext i
    have bit := congrArg (PowerSeries.coeff i) equal
    simp only [PowerSeries.coeff_mk] at bit
    by_cases hv : i ∈ v <;> by_cases hw : i ∈ w <;> simp_all
  have existsNonAlg : ∃ w, ¬ IsAlgebraic (Polynomial K) (family w) := by
    by_contra! allAlg
    let suspects := {x : A | IsAlgebraic (Polynomial K) x}
    let _ : Countable suspects := Algebraic.countable (Polynomial K) A
    let embed (w : Set Nat) : suspects := ⟨family w, allAlg w⟩
    have ct : Countable (Set Nat) :=
      (show Function.Injective embed from fun _ _ h => inj (congrArg Subtype.val h)).countable
    obtain ⟨g, onto⟩ := countable_iff_exists_surjective.mp ct
    exact Function.cantor_surjective g onto
  obtain ⟨w,hw⟩ := existsNonAlg
  exact ⟨family w, fun i hi => by simp [family, PowerSeries.coeff_mul_X_pow', Nat.not_le_of_gt hi], hw⟩

/-- Every exact forward fraction or rational inverse is algebraic over F₂[x]. -/
theorem algebraic_of_either_relation (V : PowerSeries (ZMod 2)) (A B : Polynomial (ZMod 2))
    (hb : B ≠ 0)
    (h : (B : PowerSeries (ZMod 2)) * V = (A : PowerSeries (ZMod 2)) ∨
      aeval V A = PowerSeries.X * aeval V B) :
    IsAlgebraic (Polynomial (ZMod 2)) V := by
  let K := ZMod 2
  let R := Polynomial K
  rcases h with h | h
  · refine ⟨C B * X - C A, ?_, ?_⟩
    · intro eq
      have term := congrArg (fun p : Polynomial R => p.coeff 1) (sub_eq_zero.mp eq)
      exact hb (by simpa using term)
    · rw [map_sub, map_mul, aeval_C, aeval_X, aeval_C, sub_eq_zero]
      exact h
  · refine ⟨A.map C - C (X : R) * B.map C, ?_, ?_⟩
    · intro eq
      apply hb
      ext n
      have term := congrArg (fun p : Polynomial R => (p.coeff n).coeff 1) (sub_eq_zero.mp eq)
      have e : (C (B.coeff n) : R).coeff 0 = (C (A.coeff n) : R).coeff 1 := by
        simpa only [coeff_C_mul, coeff_map, mul_comm (X : R), coeff_mul_X] using term.symm
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_C_of_ne_zero (by decide : (1:Nat) ≠ 0)] at e
      simpa using e
    · have comp (p : R) :
          aeval V (p.map (C : K →+* R)) = aeval V p := by
        simp only [aeval_def, eval₂_map]
        rw [RingHom.ext_zmod ((algebraMap R (PowerSeries K)).comp C) (algebraMap K (PowerSeries K))]
      rw [map_sub, map_mul, aeval_C, comp, comp, sub_eq_zero]
      change aeval V A = ((X : R) : PowerSeries K) * aeval V B
      rw [Polynomial.coe_X]
      exact h

/-- No finite prefix distinguishes the actual trace from a completion with neither rational
orientation. These completions need not satisfy the Rule 30 evolution. -/
theorem every_prefix_allows_neither_relation (N : Nat) :
    ∃ V : PowerSeries (ZMod 2),
      (∀ i < N, PowerSeries.coeff i V = PowerSeries.coeff i normalizedCenter) ∧
      ∀ A B : Polynomial (ZMod 2), B ≠ 0 →
        (B : PowerSeries (ZMod 2)) * V ≠ (A : PowerSeries (ZMod 2)) ∧
        aeval V A ≠ PowerSeries.X * aeval V B := by
  obtain ⟨V,hpref,htr⟩ := transcendental_completion N
  exact ⟨V,hpref,fun A B hb =>
    ⟨fun h => htr (algebraic_of_either_relation V A B hb (.inl h)),
     fun h => htr (algebraic_of_either_relation V A B hb (.inr h))⟩⟩

/- The approximation, gain-of-one and limit arguments in this section are adapted from
Bropdrop/AI-Discovery v0.4.0-rc.1, studies/discovery-v/lean/PointedPolynomialExistence.lean. -/
namespace DriverCompletion

open PowerSeries
variable {R : Type*} [CommRing R]

private noncomputable def approximation (P : Polynomial R) : ℕ → PowerSeries R
  | 0 => 0
  | n+1 => PowerSeries.X * P.eval₂ PowerSeries.C (approximation P n)

/-- One application of the implicit operator gains one power of PowerSeries.X. -/
private theorem gains_one (P : Polynomial R) (U V : PowerSeries R) (n : ℕ)
    (h : PowerSeries.X^n ∣ U-V) :
    PowerSeries.X^(n+1) ∣ PowerSeries.X*P.eval₂ PowerSeries.C U - PowerSeries.X*P.eval₂ PowerSeries.C V := by
  obtain ⟨B,hB⟩ := h
  have he : U-V ∣ P.eval₂ PowerSeries.C U - P.eval₂ PowerSeries.C V := by
    simpa only [Polynomial.eval_map] using Polynomial.sub_dvd_eval_sub U V (P.map PowerSeries.C)
  obtain ⟨W,hW⟩ := he
  use B*W
  rw [← mul_sub,hW,hB,pow_succ]
  ring

private theorem approximation_step (P : Polynomial R) (n : ℕ) :
    PowerSeries.X^n ∣ approximation P (n+1)-approximation P n := by
  induction n with
  | zero => simp
  | succ n ih => exact gains_one P _ _ n ih

private theorem coefficient_stable (P : Polynomial R) (i m : ℕ) (hm : i+1≤m) :
    coeff i (approximation P m) = coeff i (approximation P (i+1)) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h := PowerSeries.X_pow_dvd_iff.mp (approximation_step P m) i (by omega)
    rw [map_sub, sub_eq_zero] at h
    exact h.trans ih

private noncomputable def solution (P : Polynomial R) : PowerSeries R :=
  PowerSeries.mk fun i => coeff i (approximation P (i+1))

private theorem solution_accuracy (P : Polynomial R) (n : ℕ) :
    PowerSeries.X^n ∣ solution P - approximation P n := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  rw [map_sub,sub_eq_zero,solution,coeff_mk]
  exact (coefficient_stable P i n (by omega)).symm

private theorem solution_equation (P : Polynomial R) :
    solution P = PowerSeries.X * P.eval₂ PowerSeries.C (solution P) := by
  ext i
  have delta := gains_one P (solution P) (approximation P i) i (solution_accuracy P i)
  have h := PowerSeries.X_pow_dvd_iff.mp delta i (by omega)
  rw [map_sub,sub_eq_zero] at h
  simpa only [solution, coeff_mk, approximation] using h.symm


/-- Every tested prefix is compatible with an infinite exact polynomial-driver solution of
each prescribed degree strictly higher than the precision. -/
theorem every_higher_degree_completion (N m : Nat) (hm : N < m) :
    ∃ (P : Polynomial (ZMod 2)) (V : PowerSeries (ZMod 2)), P.natDegree = m ∧
      V = PowerSeries.X * Polynomial.aeval V P ∧
      ∀ i < N, coeff i V = coeff i normalizedCenter := by
  obtain ⟨Q, hQ, fit⟩ := every_prefix_has_driver N
  let P := Q + Polynomial.X^m
  have deg : P.natDegree = m := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using lt_of_le_of_lt hQ hm),
      Polynomial.natDegree_X_pow]
  let V := solution P
  have fixed : V = PowerSeries.X * Polynomial.aeval V P := solution_equation P
  have truncated : PowerSeries.X^N ∣ series center - Polynomial.aeval normalizedCenter P := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, sub_eq_zero]
    simp only [P, map_add, map_pow, Polynomial.aeval_X]
    rw [fit i hi]
    have shift : normalizedCenter ^ m = (series center)^m * PowerSeries.X^m := by
      rw [normalizedCenter, mul_comm, mul_pow]
    rw [shift, PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega), add_zero]
  have residual : PowerSeries.X^N ∣ normalizedCenter - PowerSeries.X * Polynomial.aeval normalizedCenter P := by
    rw [normalizedCenter, ← mul_sub]
    exact dvd_mul_of_dvd_right truncated _
  have close (k : Nat) (hk : k ≤ N) : PowerSeries.X^k ∣ normalizedCenter - V := by
    induction k with
    | zero => simp
    | succ k ih =>
      have more := gains_one P normalizedCenter V k (ih (by omega))
      change PowerSeries.X^(k+1) ∣ PowerSeries.X * Polynomial.aeval normalizedCenter P -
        PowerSeries.X * Polynomial.aeval V P at more
      rw [← fixed] at more
      have sum := dvd_add ((pow_dvd_pow PowerSeries.X hk).trans residual) more
      simpa using sum
  refine ⟨P,V,deg,fixed,fun i hi => ?_⟩
  have h := PowerSeries.X_pow_dvd_iff.mp (close N le_rfl) i hi
  exact (sub_eq_zero.mp (by simpa only [map_sub] using h)).symm

end DriverCompletion

end Rule30Submission
