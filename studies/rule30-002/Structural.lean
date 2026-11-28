import Rule30Submission

namespace Rule30Submission.Structural

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen

abbrev Row := Int → Bool

/-- The linear part after the old row's run ends have been subtracted. -/
def wave (u : Row) (i : Int) : Bool := xor (u (i-1)) (u (i+1))

def runEnd (u : Row) (i : Int) : Bool := u i && !u (i+1)

theorem corrected_step (t : Nat) (i : Int) :
    xor (cell (t+1) i) (runEnd (cell t) i) = wave (cell t) i := by
  change xor (rule _ _ _) _ = _
  unfold rule runEnd wave
  cases cell t (i-1) <;> cases cell t i <;> cases cell t (i+1) <;> rfl

def current (w u : Row) (i : Int) : Bool :=
  xor (w i && u (i-1)) (w (i-1) && u i)

private theorem local_pairing (w u : Row) (i : Int) :
    xor (w i && wave u i) (wave w i && u i) =
      xor (current w u i) (current w u (i+1)) := by
  simp only [wave, current, Int.add_sub_cancel]
  cases w (i-1) <;> cases w i <;> cases w (i+1) <;>
    cases u (i-1) <;> cases u i <;> cases u (i+1) <;> rfl

/-- Weighted finite-interval balance with both boundary currents explicit.
The interval is half-open and its length can be zero. -/
theorem weighted_interval_balance (w : Row) (t : Nat) (a : Int) (n : Nat) :
    intervalParity (fun i => xor
      (w i && xor (cell (t+1) i) (runEnd (cell t) i))
      (wave w i && cell t i)) a n =
      xor (current w (cell t) a) (current w (cell t) (a+n)) := by
  induction n with
  | zero => simp [intervalParity]
  | succ n ih =>
    change xor (intervalParity _ a n) _ = _
    rw [ih]
    dsimp only
    rw [corrected_step, local_pairing]
    simp [Int.add_assoc]

/-- Repeated application of the spatial wave operator. -/
def waves : Nat → Row → Row
  | 0, u => u
  | n+1, u => wave (waves n u)

private theorem waves_add (a b : Nat) (u : Row) :
    waves (a+b) u = waves a (waves b u) := by
  induction a with
  | zero => simp [waves]
  | succ a ih => rw [Nat.succ_add]; exact congrArg wave ih

/-- Frobenius collapse of all interior paths in characteristic two. -/
theorem dyadic_wave (k : Nat) (u : Row) (i : Int) :
    waves (2^k) u i = xor (u (i-(2:Int)^k)) (u (i+(2:Int)^k)) := by
  induction k generalizing u i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, waves_add, ih, ih, ih, pow_succ]
    rw [show i - (2:Int)^k - 2^k = i - 2^k * 2 by ring,
        show i + (2:Int)^k + 2^k = i + 2^k * 2 by ring]
    simp

/-- Exact kernel of the adjoint at every dyadic horizon, on the full integer line. -/
theorem dyadic_weight_kernel (k : Nat) (w : Row) :
    (∀ i, waves (2^k) w i = false) ↔
    ∀ j, w (j+(2:Int)^(k+1)) = w j := by
  have zeroXor (a b : Bool) : xor a b = false ↔ a = b := by cases a <;> cases b <;> decide
  simp only [dyadic_wave, zeroXor, pow_succ]
  constructor
  · intro h j
    specialize h (j+2^k)
    rw [show j+(2:Int)^k-2^k=j by ring, show j+(2:Int)^k+2^k=j+2^k*2 by ring] at h
    exact h.symm
  · intro h i
    specialize h (i-2^k)
    rw [show i-(2:Int)^k+2^k*2=i+2^k by ring] at h
    exact h.symm

/-- On every interval and every row, discarding the interior term is valid
exactly for the two-periodic weights. Length-one intervals already test necessity. -/
theorem boundary_only_iff (w : Row) :
    (∀ (u : Row) (a : Int) (n : Nat),
      intervalParity (fun i => w i && wave u i) a n =
        xor (current w u a) (current w u (a+n))) ↔
    ∀ j, w (j+2) = w j := by
  have criterion := dyadic_weight_kernel 0 w
  change (∀ i, wave w i = false) ↔ ∀ j, w (j+2) = w j at criterion
  rw [← criterion]
  constructor
  · intro h i
    let u : Row := fun j => decide (j=i)
    have one := h u i 1
    have localEq := local_pairing w u i
    have ui : u i = true := by simp [u]
    simp [intervalParity] at one
    rw [← one, ui, Bool.and_true] at localEq
    cases v : (w i && wave u i) <;> cases z : wave w i <;> simp_all
  · intro h u a n
    induction n with
    | zero => simp [intervalParity]
    | succ n ih =>
      have localEq := local_pairing w u (a+n)
      rw [h, Bool.false_and, Bool.xor_false] at localEq
      change xor (intervalParity _ a n) _ = _
      rw [ih]
      dsimp only
      rw [localEq]
      simp [Int.add_assoc]


/-- A source at each time step is transported by the same wave operator.
The recursion accumulates all sources between times t and t+n. -/
def sources (t : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => fun i => xor (wave (sources t n) i) (runEnd (cell (t+n)) i)

private theorem xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem time_balance (t n : Nat) (i : Int) :
    cell (t+n) i = xor (waves n (cell t) i) (sources t n i) := by
  induction n generalizing i with
  | zero => simp [waves, sources]
  | succ n ih =>
    have h := corrected_step (t+n) i
    have step : cell (t+n+1) i = xor (wave (cell (t+n)) i) (runEnd (cell (t+n)) i) := by
      rw [← h]; simp
    rw [Nat.add_succ, step]
    simp only [waves, sources, wave, ih (i-1), ih (i+1)]
    rw [xor_four]
    simp

/-- Exact Rule 30 evolution across a dyadic time interval, with both past
endpoints and the nonlinear run-end sources. -/
theorem dyadic_time_balance (t k : Nat) (i : Int) :
    cell (t+2^k) i = xor (xor (cell t (i-(2:Int)^k)) (cell t (i+(2:Int)^k)))
                          (sources t (2^k) i) := by
  rw [time_balance t (2^k) i, dyadic_wave]

private theorem pair_window_impossible {x y : Nat} (hxy : x < y)
    (hc : ∀ j, j ≤ y → center (x+j) = center (y+j))
    (hm : ∀ j, j < y → leftParity (x+j) = leftParity (y+j)) : False := by
  apply window_jen hxy hc
  intro j hj
  have h := hm j hj
  simp only [left_parity_eq_masked_right, center] at h
  have c := hc j (by omega)
  change cell (x+j) 0 = cell (y+j) 0 at c
  unfold orCol
  simp only [Int.zero_add]
  rw [c] at h ⊢
  cases v : cell (y+j) 0 <;> simp_all

open Rule30Equivalents.PowerSeriesF2
open scoped Polynomial
private abbrev F := ZMod 2
private abbrev PS := PowerSeries F

/-- Finite-prefix version of the coefficient calculation in the kit's
LinearRelations.eventuallyPeriodic_of_mul_eq. The trailing degree accounts for
denominators divisible by X. No inverse series is used. -/
private theorem finite_recurrence {b : Nat → Bool} {A B : Polynomial F}
    {d N : Nat} (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hb : B ≠ 0)
    (matchCoeff : ∀ i < N, PowerSeries.coeff i (A : PS) =
                        PowerSeries.coeff i (series b * (B : PS))) :
    ∃ w ≤ d, ∃ f : (Fin w → Bool) → Bool, ∀ t, d < t → t+d < N →
      b (t+w) = f (fun m => b (t+m)) := by
  classical
  let D := B.natDegree
  let v := B.natTrailingDegree
  have hv : v ≤ D := Polynomial.natTrailingDegree_le_natDegree B
  have hn : B.coeff v ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hb
  let w := D-v
  refine ⟨w, by dsimp [w,D]; omega, fun bits => decide
    (B.coeff v = -∑ m : Fin w, B.coeff (D-m) * (if bits m then 1 else 0)), ?_⟩
  intro t ht endTime
  have h0 : PowerSeries.coeff (t+D) ((B : PS) * series b) = 0 := by
    rw [mul_comm, ← matchCoeff _ (by dsimp [D]; omega), Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Rule30Equivalents.LinearRelations.coeff_coe_mul_add_natDegree] at h0
  change ∑ m ∈ Finset.range (D+1), B.coeff (D-m) * PowerSeries.coeff (t+m) (series b) = 0 at h0
  rw [show D+1=(w+1)+v by dsimp [w]; omega, Finset.sum_range_add, Finset.sum_range_succ] at h0
  have hz : ∑ m ∈ Finset.range v, B.coeff (D-(w+1+m)) *
      PowerSeries.coeff (t+(w+1+m)) (series b) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by change D-(w+1+m)<v; dsimp [w]; omega), zero_mul]
  rw [hz, add_zero, show D-w=v by dsimp [w]; omega] at h0
  simp only [coeff_series] at h0
  rw [← Fin.sum_univ_eq_sum_range (fun m => B.coeff (D-m) * bit b (t+m)) w] at h0
  unfold bit at h0
  dsimp only
  cases e : b (t+w)
  · rw [e, ite_eq_right (by simp), mul_zero, add_zero] at h0
    rw [h0, neg_zero]
    exact (decide_eq_false hn).symm
  · rw [e, ite_eq_left rfl, mul_one] at h0
    exact (decide_eq_true (eq_neg_of_add_eq_zero_right h0)).symm

abbrev PrefixExcludes (b : Nat → Bool) (d N : Nat) : Prop :=
  Separates (fun q => (q : PS)) (series b) d N

private theorem determined_of_failure {b : Nat → Bool} {d N : Nat}
    (h : ¬PrefixExcludes b d N) :
    ∃ w ≤ d, ∃ f : (Fin w → Bool) → Bool, ∀ t, d < t → t+d < N →
      b (t+w) = f (fun m => b (t+m)) := by
  classical
  unfold PrefixExcludes Separates at h
  push Not at h
  obtain ⟨A,B,hb,coeffs⟩ := h
  have deg (q : Polynomial.degreeLT F (d+1)) : q.val.natDegree ≤ d := by
    have hq := (Polynomial.mem_degreeLT.mp q.property)
    by_cases zero : q.val = 0
    · simp [zero]
    · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt zero).mpr hq)
  apply finite_recurrence (deg A) (deg B) _ coeffs
  exact fun e => hb (e ▸ Polynomial.coe_zero)

private theorem extend_window {b : Nat → Bool} {d N x y L : Nat}
    (h : ¬PrefixExcludes b d N) (start : d < x) (xy : x < y) (stop : y+L+d < N)
    (hw : ∀ i : Fin d, b (x+i) = b (y+i)) :
    ∀ j, j ≤ L → b (x+j) = b (y+j) := by
  obtain ⟨w,wd,f,recurs⟩ := determined_of_failure h
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases small : j < d
    · exact hw ⟨j,small⟩
    have harg : (fun m : Fin w => b (x+(j-w)+m)) = (fun m : Fin w => b (y+(j-w)+m)) := by
      funext m
      have := ih (j-w+m) (by have := m.isLt; omega) (by have := m.isLt; omega)
      simpa only [Nat.add_assoc] using this
    have eqx := recurs (x+(j-w)) (by omega) (by omega)
    have eqy := recurs (y+(j-w)) (by omega) (by omega)
    rw [harg] at eqx
    simpa only [Nat.add_assoc, Nat.sub_add_cancel (show w ≤ j by omega)] using eqx.trans eqy.symm

/-- There are only three possible joint readings. A black center masks the right bit. -/
private def jointSymbol (t : Nat) : Fin 3 :=
  if center t then 2 else if leftParity t then 1 else 0

private theorem decode_symbol (t : Nat) :
    (decide (jointSymbol t = 2) = center t) ∧ (decide (jointSymbol t = 1) = leftParity t) := by
  cases e : center t <;> cases f : cell t 1 <;>
    simp [jointSymbol, left_parity_eq_masked_right, e, f]

/-- An explicit prefix length for joint degree-d rational exclusion. -/
def horizon (d : Nat) := 2*(d+1+3^d)+d+1

/-- Unconditional all-degree disjunction for the actual center and the actual
closed-left observable. The disjunction applies to whole families of fractions. -/
theorem joint_suffix_certificate (A d : Nat) :
    PrefixExcludes (fun n => center (A+n)) d (A+horizon d) ∨
    PrefixExcludes (fun n => leftParity (A+n)) d (A+horizon d) := by
  classical
  apply Classical.byContradiction
  intro bad
  push Not at bad
  let K := 3^d
  let key (n : Fin (K+1)) (m : Fin d) := jointSymbol (A+(d+1+n+m))
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by simp [K])
  have ordered : ∃ x y : Fin (K+1), x < y ∧ key x = key y := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  obtain ⟨x,y,hxy,he⟩ := ordered
  have xy : d+1+x.val < d+1+y.val := by have := Fin.lt_def.mp hxy; omega
  have bound : (d+1+y.val)+(A+(d+1+y.val))+d < A+horizon d := by
    change (d+1+y.val)+(A+(d+1+y.val))+d < A+(2*(d+1+K)+d+1)
    have := y.isLt
    omega
  have symbols (i : Fin d) : jointSymbol (A+(d+1+x+i)) = jointSymbol (A+(d+1+y+i)) := congrFun he i
  apply pair_window_impossible (Nat.add_lt_add_left xy A)
  · have eqs := extend_window bad.1 (by omega) xy bound (fun i => (decode_symbol _).1.symm.trans <|
          (congrArg (fun z : Fin 3 => decide (z=2)) (symbols i)).trans (decode_symbol _).1)
    simpa only [Nat.add_assoc] using eqs
  · have eqs := extend_window bad.2 (by omega) xy bound (fun i => (decode_symbol _).2.symm.trans <|
          (congrArg (fun z : Fin 3 => decide (z=1)) (symbols i)).trans (decode_symbol _).2)
    intro j hj
    simpa only [Nat.add_assoc] using eqs j (Nat.le_of_lt hj)

theorem joint_degree_certificate (d : Nat) :
    PrefixExcludes center d (horizon d) ∨ PrefixExcludes leftParity d (horizon d) := by
  simpa using joint_suffix_certificate 0 d

/-- The actual single seed already tests necessity for every weight. Each site
is black on one of the two expanding edges, so no artificial input row is needed. -/
theorem seed_boundary_only_iff (w : Row) :
    (∀ t (a : Int) (n : Nat),
      intervalParity (fun i => w i && xor (cell (t+1) i) (runEnd (cell t) i)) a n =
        xor (current w (cell t) a) (current w (cell t) (a+n))) ↔
    ∀ j, w (j+2) = w j := by
  simp only [corrected_step]
  constructor
  · intro h
    apply (dyadic_weight_kernel 0 w).mp
    intro i
    change wave w i = false
    obtain ⟨t, ht⟩ : ∃ t, cell t i = true := by
      cases i with
      | ofNat n =>
        refine ⟨n, ?_⟩
        simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero n
      | negSucc n => exact ⟨n+1,cell_left_edge (n+1)⟩
    have one := h t i 1
    simp [intervalParity] at one
    have localEq := local_pairing w (cell t) i
    rw [← one, ht, Bool.and_true] at localEq
    cases v : (w i && wave (cell t) i) <;> cases z : wave w i <;> simp_all
  · exact fun h t => (boundary_only_iff w).mpr h (cell t)

/-- Under a proposed center period, the parity stream alone has a finite
degree certificate even when the rational approximation starts over at A. -/
theorem periodic_parity_certificate {T P : Nat} (pos : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) (d A : Nat) (ha : T ≤ A) :
    PrefixExcludes (fun n => leftParity (A+n)) d (A+2*(d+1+2^d*P)+d+1) := by
  classical
  apply Classical.byContradiction
  intro fail
  let key (n : Fin (2^d+1)) (i : Fin d) := leftParity (A+(d+1+n.val*P+i))
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt key (by simp)
  have ordered : ∃ x y : Fin (2^d+1), x < y ∧ key x = key y := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a,b,h,eq⟩
    · exact ⟨b,a,h,eq.symm⟩
  obtain ⟨x,y,hxy,he⟩ := ordered
  have xy : d+1+x.val*P < d+1+y.val*P :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hxy) pos) _
  have bound : (d+1+y.val*P)+(A+(d+1+y.val*P))+d < A+2*(d+1+2^d*P)+d+1 := by
    have := Nat.mul_le_mul_right P (Nat.le_of_lt_succ y.isLt)
    omega
  apply pair_window_impossible (Nat.add_lt_add_left xy A)
  · intro j _
    have move (z : Nat) := periodic_mul per z (A+(d+1)+j) (by omega)
    convert (move x).trans (move y).symm using 1 <;> congr 1 <;> omega
  · have allEq := extend_window fail (by omega) xy bound (fun i => congrFun he i)
    intro j hj
    simpa only [Nat.add_assoc] using allEq j (Nat.le_of_lt hj)

private theorem parity_aperiodic_of_periodic (hc : EventuallyPeriodic center) :
    ¬EventuallyPeriodic leftParity := by
  intro hm
  obtain ⟨T,P,pos,cp,mp⟩ := common_period hc hm
  have grow : ∀ k, k ≤ repunit 2 k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih => have := repunit_strict (d:=2) (by decide) k; omega
  obtain ⟨s,lo,_,ne⟩ := left_parity_between_repunits pos (d:=2) (by decide) cp
    (T+P) (by have := grow (T+P); omega)
  have := grow (T+P)
  have eq := mp (s-P) (by omega)
  rw [Nat.sub_add_cancel (by omega : P ≤ s)] at eq
  exact ne eq

/-- T+r is a phase anchor on the periodic tail. -/
def tick (T P r m : Nat) := T+r+m*P

/-- One fixed white phase carries a nonperiodic stream on BOTH sides
simultaneously. All its left and right readings differ by one fixed XOR bit. -/
theorem shared_aperiodic_phase {T P : Nat} (pos : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) :
    ∃ r < P, (∀ m, center (tick T P r m) = false) ∧
      (∀ m, leftParity (tick T P r m) = cell (tick T P r m) 1) ∧
      (∀ m, cell (tick T P r m) (-1) = xor (center (T+r+1)) (cell (tick T P r m) 1)) ∧
      ¬EventuallyPeriodic (fun m => cell (tick T P r m) 1) ∧
      ¬EventuallyPeriodic (fun m => cell (tick T P r m) (-1)) := by
  classical
  have phase : ∃ r < P, ¬EventuallyPeriodic (fun m => leftParity (tick T P r m)) := by
    by_contra! h
    apply parity_aperiodic_of_periodic ⟨T,P,pos,per⟩
    apply (Rule30Equivalents.TransformsSeeds.eventuallyPeriodic_shift_iff leftParity T).mp
    apply Rule30Equivalents.TransformsSeeds.eventuallyPeriodic_of_decimations pos
    intro r hr
    simpa only [tick, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm] using h r hr
  obtain ⟨r,hr,bad⟩ := phase
  have c (m : Nat) : center (tick T P r m) = center (T+r) := periodic_mul per m _ (by omega)
  have white : center (T+r) = false := by
    cases e : center (T+r) with
    | false => rfl
    | true =>
      exfalso
      apply bad
      refine ⟨0,1,by decide,fun m _ => ?_⟩
      simp only [left_parity_eq_masked_right, c, e, Bool.not_true, Bool.false_and]
  have w (m : Nat) := (c m).trans white
  have mask (m : Nat) : leftParity (tick T P r m) = cell (tick T P r m) 1 := by
    simp [left_parity_eq_masked_right, w]
  have mirror (m : Nat) : cell (tick T P r m) (-1) =
      xor (center (T+r+1)) (cell (tick T P r m) 1) := by
    have next := periodic_mul per m (T+r+1) (by omega)
    rw [show T+r+1+m*P=tick T P r m+1 by unfold tick; omega] at next
    have l := left_of_white (tick T P r m) 0 (w m)
    change cell (tick T P r m) (-1) = xor (center (tick T P r m+1)) (cell (tick T P r m) 1) at l
    rwa [next] at l
  have right : ¬EventuallyPeriodic (fun m => cell (tick T P r m) 1) := by
    intro h
    apply bad
    simpa only [mask] using h
  refine ⟨r,hr,w,mask,mirror,right,?_⟩
  rintro ⟨A,Q,hq,h⟩
  apply right
  refine ⟨A,Q,hq,fun m hm => ?_⟩
  have eq := h m hm
  change cell (tick T P r (m+Q)) (-1) = cell (tick T P r m) (-1) at eq
  rw [mirror,mirror] at eq
  cases center (T+r+1) <;> simpa using eq

/-- Force a proposed trace at the origin, retaining the actual seed outside it
at time zero and the exact local rule at every noncentral site. -/
def driven (b : Nat → Bool) : Nat → Row
  | 0 => fun i => if i=0 then b 0 else false
  | t+1 => fun i => if i=0 then b (t+1) else
      rule (driven b t (i-1)) (driven b t i) (driven b t (i+1))

private theorem driven_center (b : Nat → Bool) (t : Nat) : driven b t 0 = b t := by
  cases t <;> simp [driven]

private theorem driven_exterior (b : Nat → Bool) (t : Nat) (i : Int) (hi : i < -(t:Int)) :
    driven b t i = false := by
  induction t generalizing i with
  | zero => simp [driven, show i ≠ 0 by omega]
  | succ t ih =>
    simp [driven, show i ≠ 0 by omega, ih (i-1) (by omega), ih i (by omega),
      ih (i+1) (by omega), rule]

/-- Closed-left observable evaluated on forced halves with the proposed trace. -/
def drivenParity (b : Nat → Bool) (t : Nat) : Bool :=
  xor (b (t+1)) (intervalParity (fun i => xor (driven b (t+1) i)
                       (runEnd (driven b t) i)) (-(t:Int)-1) (t+1))

private theorem driven_flux (b : Nat → Bool) (t : Nat) (a : Int) (n : Nat) (endCut : a+n ≤ 0) :
    intervalParity (fun i => xor (driven b (t+1) i) (runEnd (driven b t) i)) a n =
      xor (current (fun _ => true) (driven b t) a) (current (fun _ => true) (driven b t) (a+n)) := by
  induction n with
  | zero => simp [intervalParity]
  | succ n ih =>
    change xor (intervalParity _ a n) _ = _
    rw [ih (by omega)]
    dsimp only
    have localEq := local_pairing (fun _ => true) (driven b t) (a+n)
    simp only [wave, Bool.xor_self, Bool.false_and, Bool.true_and, Bool.xor_false] at localEq
    have ruleEq (l c r : Bool) : xor (rule l c r) (c && !r) = xor l r := by
      cases l <;> cases c <;> cases r <;> rfl
    simp only [driven, ite_eq_right (show a+(n:Int) ≠ 0 by omega), runEnd, ruleEq, localEq]
    simp [Int.add_assoc]

private theorem driven_parity_local (b : Nat → Bool) (t : Nat) :
    drivenParity b t = xor (b (t+1)) (xor (driven b t (-1)) (b t)) := by
  unfold drivenParity
  rw [driven_flux b t _ _ (by omega)]
  simp [current, driven_center, driven_exterior b t (-(t:Int)-1) (by omega),
    driven_exterior b t (-(t:Int)-1-1) (by omega)]

/-- The two halves disagree when their parity messages differ. -/
def defect (b : Nat → Bool) (t : Nat) :=
  xor (drivenParity b t) ((!b t) && driven b t 1)

/-- The mismatch of the two boundary observables is exactly the error in
the proposed central update, on arbitrary candidate traces. -/
theorem defect_eq_update_error (b : Nat → Bool) (t : Nat) :
    defect b t = xor (b (t+1)) (rule (driven b t (-1)) (b t) (driven b t 1)) := by
  unfold defect
  rw [driven_parity_local]
  cases b (t+1) <;> cases driven b t (-1) <;> cases b t <;> cases driven b t 1 <;> rfl

private theorem xor_zero (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem driven_agrees (b : Nat → Bool) (t : Nat)
    (matchTrace : ∀ s ≤ t, b s = center s) : driven b t = cell t := by
  induction t with
  | zero =>
    funext i
    by_cases h : i=0
    · subst i; exact (driven_center b 0).trans (matchTrace 0 (by omega))
    · simp [driven, cell, h]
  | succ t ih =>
    have eq := ih (fun s hs => matchTrace s (by omega))
    funext i
    by_cases h : i=0
    · subst i; exact (driven_center b _).trans (matchTrace _ (by omega))
    · simp [driven, h, eq, cell]

/-- Exact finite-time gluing at the single seed. Through tick n all proposed
bits are correct iff every earlier parity defect vanishes. -/
theorem prefix_iff_no_defect {b : Nat → Bool} (first : b 0 = true) (n : Nat) :
    (∀ s ≤ n, b s = center s) ↔ ∀ s < n, defect b s = false := by
  have next (t : Nat) (h : ∀ s ≤ t, b s = center s) :
      defect b t = false ↔ b (t+1) = center (t+1) := by
    rw [defect_eq_update_error, xor_zero, driven_agrees b t h, h t le_rfl]
    rfl
  induction n with
  | zero => simp [first, center, cell]
  | succ n ih =>
    constructor
    · intro h s hs
      exact (next s (fun j hj => h j (by omega))).mpr (h _ (by omega))
    · intro h
      have prev := ih.mpr (fun s hs => h s (by omega))
      intro s hs
      by_cases e : s ≤ n
      · exact prev s e
      · have eq : s = n+1 := by omega
        subst s
        exact (next n prev).mp (h n (by omega))

theorem true_driven_parity (t : Nat) : drivenParity center t = leftParity t := by
  have h := (prefix_iff_no_defect (b:=center) rfl (t+1)).mp (fun _ _ => rfl) t (by omega)
  unfold defect at h
  rw [xor_zero, driven_agrees center t (fun _ _ => rfl), ← left_parity_eq_masked_right] at h
  exact h

/-- Exact remaining condition for the official prize target, allowing every
period and transient. The candidate starts with the true seed bit. -/
theorem problem1_iff_periodic_candidate_defect : Problem1 ↔
    ∀ b : Nat → Bool, b 0 = true → EventuallyPeriodic b → ∃ t, defect b t = true := by
  constructor
  · intro goal b first ep
    by_contra! h
    have eq : b = center := by
      funext t
      exact ((prefix_iff_no_defect first t).mpr (fun s _ => by simpa using h s)) t le_rfl
    exact goal (eq ▸ ep)
  · intro h ep
    obtain ⟨t,yes⟩ := h center rfl ep
    have no := (prefix_iff_no_defect (b:=center) rfl (t+1)).mp (fun _ _ => rfl) t (by omega)
    rw [yes] at no
    contradiction

/-- Sharp adversarial test of any uniform fixed horizon. A purely periodic
word can first violate the forced boundary balance at any prescribed tick. -/
theorem prescribed_first_defect (n : Nat) : ∃ b : Nat → Bool,
    b 0 = true ∧ (∀ t, b (t+(n+2)) = b t) ∧
    (∀ s < n, defect b s = false) ∧ defect b n = true := by
  let b := fun t => let r := t%(n+2)
                    if r = n+1 then !center r else center r
  have agree (t : Nat) (ht : t ≤ n) : b t = center t := by
    simp [b, Nat.mod_eq_of_lt (show t < n+2 by omega), show t ≠ n+1 by omega]
  have first : b 0 = true := agree 0 (by omega)
  have correct := (prefix_iff_no_defect first n).mp agree
  refine ⟨b,first,fun t => by simp [b], correct, ?_⟩
  cases e : defect b n with
  | true => rfl
  | false =>
    exfalso
    have more := (prefix_iff_no_defect first (n+1)).mpr (fun s hs => by
      by_cases h : s<n
      · exact correct s h
      · rwa [show s=n by omega])
    have wrong := more (n+1) le_rfl
    simp [b, Nat.mod_eq_of_lt (show n+1<n+2 by omega)] at wrong

def timeParity (b : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (timeParity b a n) (b (a+n))

/-- A black cell immediately to the right of a white one, across cut i. -/
def bond (i : Int) (t : Nat) := (!cell t i) && cell t (i+1)

/-- The derivative of a column equals its left input plus its right bond.
Summing over time leaves only the two endpoint readings of that column. -/
theorem temporal_cut_balance (i : Int) (a n : Nat) :
    xor (cell a i) (cell (a+n) i) =
      xor (timeParity (fun t => cell t (i-1)) a n) (timeParity (bond i) a n) := by
  have step (l c r : Bool) : xor c (rule l c r) = xor l ((!c) && r) := by
    cases l <;> cases c <;> cases r <;> rfl
  induction n with
  | zero => simp [timeParity]
  | succ n ih =>
    have localEq := step (cell (a+n) (i-1)) (cell (a+n) i) (cell (a+n) (i+1))
    change xor (cell (a+n) i) (cell (a+n+1) i) = xor (cell (a+n) (i-1)) (bond i (a+n)) at localEq
    simp only [timeParity, Nat.add_succ]
    rw [xor_four, ← ih, ← localEq]
    simp

private theorem timeParity_congr {f : Nat → Bool} {a b : Nat} (n : Nat)
    (h : ∀ j, j < n → f (a+j) = f (b+j)) : timeParity f a n = timeParity f b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [timeParity,timeParity, ih (fun j hj => h j (by omega)), h n (by omega)]

/-- An eventual center word forces a fixed white phase where the parity of
white-to-black bonds from column 1 to 2 during consecutive full periods
is itself nonperiodic. The bits at that phase on column 1 are nonperiodic too. -/
theorem second_bond_blocks {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → center (t+P) = center t) :
    ∃ r < P, (∀ m, center (tick T P r m) = false) ∧
      ¬EventuallyPeriodic (fun m => cell (tick T P r m) 1) ∧
      ¬EventuallyPeriodic (fun m => timeParity (bond 1) (tick T P r m) P) := by
  obtain ⟨r,hr,white,_,_,right,_⟩ := shared_aperiodic_phase hp per
  refine ⟨r,hr,white,right,?_⟩
  have parityEq (m : Nat) : timeParity center (tick T P r m) P = timeParity center (T+r) P := by
    apply timeParity_congr
    intro j _
    have eq := periodic_mul per m (T+r+j) (by omega)
    rwa [show T+r+j+m*P = tick T P r m+j by unfold tick; omega] at eq
  have deriv (m : Nat) : Rule30Equivalents.TransformsSeeds.xorDeriv
      (fun k => cell (tick T P r k) 1) m =
      xor (timeParity center (T+r) P) (timeParity (bond 1) (tick T P r m) P) := by
    have e := temporal_cut_balance 1 (tick T P r m) P
    change xor _ _ = xor (timeParity center _ _) _ at e
    rw [parityEq] at e
    simpa only [Rule30Equivalents.TransformsSeeds.xorDeriv, tick, Nat.succ_mul, Nat.add_assoc] using e
  rintro ⟨B,Q,hq,h⟩
  apply right
  apply (Rule30Equivalents.TransformsSeeds.eventuallyPeriodic_xorDeriv_iff _).mp
  refine ⟨B,Q,hq,fun m hm => ?_⟩
  rw [deriv,deriv]
  exact congrArg (xor (timeParity center (T+r) P)) (h m hm)

/-- In every sufficiently late repunit gap there is a white tick s for
which the preceding P-tick parities of the center and the second bond differ. -/
theorem second_bond_repunit {T P d : Nat} (hp : 0 < P) (hd : 2 ≤ d)
    (per : ∀ t, T ≤ t → center (t+P) = center t) (k : Nat)
    (hk : T+P ≤ repunit d k+1) :
    ∃ s, repunit d k < s ∧ s < repunit d (k+1) ∧ center s = false ∧
      timeParity center (s-P) P ≠ timeParity (bond 1) (s-P) P := by
  obtain ⟨s,lo,hi,w,ne⟩ := mismatch_between_repunits hp hd per k hk
  refine ⟨s,lo,hi,w,?_⟩
  have e := temporal_cut_balance 1 (s-P) P
  change xor _ _ = xor (timeParity center _ _) _ at e
  rw [Nat.sub_add_cancel (by omega : P ≤ s)] at e
  intro same
  rw [same, Bool.xor_self, xor_zero] at e
  exact ne e.symm

end Rule30Submission.Structural
