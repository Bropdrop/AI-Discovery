import Base009

namespace Rule30Submission.DiagonalRefinement
open Ruliology.CellularAutomata Rule30Prize Rule30Diagonals Rule30LeftReset
open Rule30Submission.NonlinearParity Rule30Submission.GlobalRank

def Clock (f : ℕ → Bool) (P T : ℕ) := ∀ t ≥ T, f (t+P)=f t

/-- Exact lag error for a diagonal once its two driving histories agree across the lag. -/
theorem lag_step {a g x : ℕ → Bool} {P t : ℕ}
    (step : ∀ n, x (n+1)=xor (a n) (g n || x n))
    (ha : a (t+P)=a t) (hg : g (t+P)=g t) :
    (x (t+1+P)≠x (t+1)) ↔ x (t+P)≠x t ∧ g t=false := by
  rw [show t+1+P=(t+P)+1 by omega,step,step,ha,hg]
  cases a t <;> cases g t <;> cases x t <;> cases x (t+P) <;> decide

/-- An existing mismatch survives exactly the initial uninterrupted white run. -/
theorem lag_survival {a g x : ℕ → Bool} {P T : ℕ}
    (step : ∀ n, x (n+1)=xor (a n) (g n || x n))
    (ha : Clock a P T) (hg : Clock g P T) (n : ℕ) :
    (x (T+n+P)≠x (T+n)) ↔ x (T+P)≠x T ∧ ∀ k<n, g (T+k)=false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [←Nat.add_assoc,lag_step step (ha _ (by omega)) (hg _ (by omega)),ih]
    constructor
    · rintro ⟨⟨bad,h⟩,last⟩
      exact ⟨bad,fun k hk => if e : k=n then e ▸ last else h k (by omega)⟩
    · rintro ⟨bad,h⟩
      exact ⟨⟨bad,fun k hk => h k (by omega)⟩,h n (by omega)⟩

/-- The first reset gives the precise earliest output onset at or after T
when the input phase initially disagrees. -/
theorem exact_reset_onset {a g x : ℕ → Bool} {P T r : ℕ}
    (step : ∀ n, x (n+1)=xor (a n) (g n || x n))
    (ha : Clock a P T) (hg : Clock g P T) (bad : x (T+P)≠x T)
    (white : ∀ k<r, g (T+k)=false) (black : g (T+r)=true) :
    Clock x P (T+r+1) ∧ ∀ s ≤ T+r, ¬ Clock x P s := by
  refine ⟨reset_periodic step ha hg (by omega) black,?_⟩
  intro s hs clock
  exact ((lag_survival step ha hg r).2 ⟨bad,white⟩) (clock _ hs)

/-- Inverse left-permutivity preserves a proposed clock including its starting tick. -/
theorem reconstruct_clock {a g x : ℕ → Bool} {P T : ℕ}
    (step : ∀ n, x (n+1)=xor (a n) (g n || x n))
    (hg : Clock g P T) (hx : Clock x P T) : Clock a P T := by
  intro t ht
  have h := hx (t+1) (by omega)
  rw [show t+1+P=(t+P)+1 by omega,step,step,hg _ ht,hx _ ht] at h
  revert h
  cases a t <;> cases a (t+P) <;> cases g t <;> cases x t <;> decide

private theorem later {n P T S : ℕ} (h : ready n P T) (le : T≤S) : ready n P S :=
  fun j hj t ht => h j hj t (le.trans ht)

private theorem double_ready {n P T : ℕ} (h : ready n P T) : ready n (2*P) T :=
  fun j hj => periodic_two (h j hj)

private theorem append_ready {n P T : ℕ} (h : ready n P T) (x : Clock (D (n+1)) P T) :
    ready (n+1) P T := by
  intro j hj
  by_cases le : j≤n
  · exact h j le
  · have e : j=n+1 := by omega
    subst j
    exact x

/-- Each extension either retains the old clock at cost at most one block, or
has a doubled clock from the same tick. The second alternative also rules out
any eventually valid old clock. -/
theorem extension_cost {n P T : ℕ} (pos : 0<P) (old : ready n P T) :
    ready (n+1) P (T+P) ∨ (¬ EvPer (D (n+1)) P ∧ ready (n+1) (2*P) T) := by
  cases n with
  | zero =>
    left
    apply append_ready (later old (by omega))
    intro t ht
    obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
    rw [show s+1+P=(s+P)+1 by omega,D_one,D_one]
  | succ k =>
    have ha := old k (by omega)
    have hg := old (k+1) le_rfl
    rcases period_or_white (D_step k) ha hg with periodic|white
    · exact Or.inl (append_ready (later old (by omega)) periodic)
    · rcases Rule30LeftAntiPeriod.white_period_or_antiperiodic (D_step k) ha white with periodic|anti
      · exact Or.inl (later (append_ready old periodic) (by omega))
      · exact Or.inr ⟨Rule30LeftAntiPeriod.EvAntiPer.not_evPer ⟨T,anti⟩,
          append_ready (double_ready old) (white_double (D_step k) ha white)⟩

private theorem eventual_cap (u j : ℕ) (hj : j ≤ 6*u) : EvPer (D j) (2^u) :=
  Rule30LeftUnbounded.EvPer.of_dvd (Rule30LeftAntiPeriod.D_evPer_pow_div_six j)
    (Nat.pow_dvd_pow 2 (by omega))

/-- Six new sites, with previous cap P and new cap 2P, cost at most 10P.
A step that first requires doubling has zero delay. -/
private theorem six_cost (n P T : ℕ) (pos : 0<P) (start : ready n P T)
    (cap : ∀ j ≤ n+6, EvPer (D j) (2*P)) : ready (n+6) (2*P) (T+10*P) := by
  have stages (r : ℕ) (hr : r≤6) :
      ready (n+r) P (T+r*P) ∨ (0<r ∧ ready (n+r) (2*P) (T+(r-1)*(2*P))) := by
    induction r with
    | zero => exact Or.inl (by simpa using start)
    | succ r ih =>
      rcases ih (by omega) with short|⟨positive,long⟩
      · rcases extension_cost pos short with stay|⟨_,grow⟩
        · left; simpa [Nat.succ_mul,Nat.add_assoc] using stay
        · right
          refine ⟨by omega,later grow ?_⟩
          simp only [Nat.add_sub_cancel,Nat.add_le_add_iff_left]
          exact Nat.mul_le_mul_left _ (by omega)
      · rcases extension_cost (by omega : 0<2*P) long with stay|⟨no,_⟩
        · right
          refine ⟨by omega,?_⟩
          have eq : (r-1)*(2*P)+2*P=r*(2*P) := by
            rw [←Nat.succ_mul, show (r-1).succ=r by omega]
          simpa only [Nat.add_sub_cancel, Nat.add_assoc,eq] using stay
        · exact False.elim (no (cap _ (by omega)))
  rcases stages 6 le_rfl with h|⟨_,h⟩
  · exact later (double_ready h) (by omega)
  · simpa only [show 6-1=5 by decide,show 5*(2*P)=10*P by omega] using h

theorem improved_onset (u : ℕ) : ready (6*u) (2^u) (10*(2^u-1)) := by
  induction u with
  | zero =>
    intro j hj t _
    have z : j=0 := by omega
    simp [z,D_zero]
  | succ u ih =>
    have grown := six_cost _ _ _ (Nat.two_pow_pos u) ih (fun j hj => by
      rw [←Nat.pow_succ']
      exact eventual_cap _ j (by omega))
    have p := Nat.two_pow_pos u
    convert grown using 1 <;> rw [pow_succ] <;> omega

/-- On any common comparison interval the parity of mismatched gates equals
the sum of its two boundary disagreements. -/
def difference (m n k : ℕ) := sample m k + sample n k

theorem interval_pairing (m n k h : ℕ) :
    strip m k h + strip n k h = difference m n k + difference m n (k+h) := by
  unfold difference
  rw [ray_segment,ray_segment]
  have zero (a : F) : a+a=0 := CharTwo.add_self_eq_zero _
  linear_combination -zero (sample m k) - zero (sample n k)

/-- At unequal lengths the remaining unpaired contribution of the longer ray
has to be included, even when all overlapping mismatches pair off. -/
theorem unequal_tail_flux (m n k : ℕ) (km : k≤m) (mn : m≤n) (equal : sample m k=sample n k) :
    strip m k (m-k)+strip n k (n-k)=difference m n m+strip n m (n-m) := by
  have hm := ray_segment m k (m-k)
  have hn := ray_segment n k (n-k)
  have ho := ray_segment n m (n-m)
  rw [Nat.add_sub_of_le km,equal] at hm
  rw [Nat.add_sub_of_le (km.trans mn)] at hn
  rw [Nat.add_sub_of_le mn] at ho
  unfold difference
  linear_combination -hm - hn + ho - CharTwo.add_self_eq_zero (sample n k)


/-- At a period increase the inhibited diagonal three places farther east
has disjoint half-lag phases and no two consecutive agreements. -/
theorem inhibited_lag {j P : ℕ} (pos : 0<P)
    (ha : EvPer (D j) P) (hg : EvPer (D (j+1)) P) (broken : ¬ EvPer (D (j+2)) P) :
    ∃ B, ∀ t ≥ B,
      (D (j+5) t && D (j+5) (t+P))=false ∧
      (D (j+5) t≠D (j+5) (t+P) ∨ D (j+5) (t+1)≠D (j+5) (t+1+P)) := by
  obtain ⟨white,_,_,⟨A,anti⟩,_,_⟩ :=
    Rule30LeftAntiPeriod.D_twin_antiperiodic_of_not_evPer pos ha hg broken
  obtain ⟨B,rec⟩ := Rule30LeftAntiPeriod.D_post_white_no11 white
  have split (t : ℕ) (h : max A B≤t) :
      (D (j+5) (t+1) && D (j+5) (t+1+P))=false := by
    rw [show t+1+P=(t+P)+1 by omega,(rec t (by omega)).1,(rec (t+P) (by omega)).1,
      anti t (by omega)]
    cases D (j+4) t <;> simp
  refine ⟨max A B+1,fun t ht => ?_⟩
  have disj : (D (j+5) t && D (j+5) (t+P))=false := by
    obtain ⟨s,rfl⟩ : ∃ s,t=s+1 := ⟨t-1,by omega⟩
    exact split s (by omega)
  refine ⟨disj,?_⟩
  by_cases eq : D (j+5) t=D (j+5) (t+P)
  · right
    rw [show t+1+P=(t+P)+1 by omega,(rec t (by omega)).1,(rec (t+P) (by omega)).1,
      anti t (by omega),←eq]
    rw [←eq] at disj
    have w : D (j+5) t=false := by simpa using disj
    rw [w]
    cases D (j+4) t <;> decide
  · exact Or.inl eq

/-- The inhibited diagonal inherits the doubled clock and genuinely breaks
the old one. The new clock follows by reset from its black and anti-periodic inputs. -/
theorem inhibited_period {j P : ℕ} (pos : 0<P)
    (ha : EvPer (D j) P) (hg : EvPer (D (j+1)) P) (broken : ¬ EvPer (D (j+2)) P) :
    EvPer (D (j+5)) (2*P) ∧ ¬ EvPer (D (j+5)) P := by
  obtain ⟨white,_,_,twin,_,_⟩ := Rule30LeftAntiPeriod.D_twin_antiperiodic_of_not_evPer pos ha hg broken
  obtain ⟨A,a⟩ := Rule30LeftAntiPeriod.D_post_white_complement white
  obtain ⟨B,b⟩ := twin.evPer_two
  obtain ⟨S,anti⟩ := twin
  let t := max A (max B S)
  have black : ∃ r≥t, D (j+4) r=true := by
    cases h : D (j+4) t
    · exact ⟨t+P,by omega,by rw [anti t (by dsimp [t]; omega),h]; rfl⟩
    · exact ⟨t,le_rfl,h⟩
  obtain ⟨r,hr,hit⟩ := black
  have driver : Clock (D (j+3)) (2*P) t := by
    intro k hk
    rw [(a _ (by dsimp [t] at hk; omega)).1,(a _ (by dsimp [t] at hk; omega)).1]
  constructor
  · exact ⟨r+1,reset_periodic (D_step (j+3)) driver (fun k hk => b k (by dsimp [t] at hk; omega)) hr hit⟩
  · obtain ⟨C,h⟩ := inhibited_lag pos ha hg broken
    rintro ⟨E,p⟩
    rcases (h (max C E) (by omega)).2 with fail|fail
    · exact fail (p _ (by omega)).symm
    · exact fail (p _ (by omega)).symm

/-- Every positive lag has an actual singleton diagonal exhibiting the
inhibited pairing law. This is a spatial witness with an explicit depth cap. -/
theorem inhibited_witness (P : ℕ) (pos : 0<P) :
    ∃ z ≤ 2^(2*P)+3, EvPer (D z) (2*P) ∧ ¬ EvPer (D z) P ∧
      ∃ B, ∀ t ≥ B, (D z t && D z (t+P))=false ∧
        (D z t≠D z (t+P) ∨ D z (t+1)≠D z (t+1+P)) := by
  obtain ⟨m,hm,no⟩ := Rule30LeftUnbounded.D_period_unbounded P pos
  obtain ⟨j,hj,ha,hg,broken⟩ := Rule30LeftAntiPeriod.exists_step_break
    (P := fun i => EvPer (D i) P) (D_zero_evper P)
      (D_one_evper P) no
  exact ⟨j+5,by omega,(inhibited_period pos ha hg broken).1,
    (inhibited_period pos ha hg broken).2,inhibited_lag pos ha hg broken⟩


/-- Given one settled period, a full phase word decides every candidate
period. An eventual additional clock pulls back to the original onset. -/
theorem finite_period_test {f : ℕ → Bool} {P T : ℕ} (pos : 0<P)
    (clock : Clock f P T) (q : ℕ) :
    EvPer f q ↔ ∀ r<P, f (T+r+q)=f (T+r) := by
  constructor
  · rintro ⟨B,h⟩ r _
    have big : B ≤ B*P := Nat.le_mul_of_pos_right B pos
    calc f (T+r+q) = f (T+r+q+B*P) := (periodic_iter clock B _ (by omega)).symm
         _ = f (T+r+B*P) := by rw [show T+r+q+B*P=T+r+B*P+q by omega,h _ (by omega)]
         _ = f (T+r) := periodic_iter clock B _ (by omega)
  · intro test
    refine ⟨T,fun t ht => ?_⟩
    let r := (t-T)%P
    let n := (t-T)/P
    have hr : r<P := Nat.mod_lt _ pos
    have eq : t=T+r+n*P := by
      have key := Nat.mod_add_div (t-T) P
      dsimp [r,n]; rw [Nat.mul_comm ((t-T)/P)]; omega
    calc f (t+q) = f (T+r+q+n*P) := by congr 1; omega
         _ = f (T+r+q) := periodic_iter clock n _ (by omega)
         _ = f (T+r) := test r hr
         _ = f t := by conv_rhs => rw [eq,periodic_iter clock n _ (by omega)]

/-- After computing a single periodic phase word, this finite test identifies
the least onset for its period (including an already periodic seed). -/
theorem least_onset_test {f : ℕ → Bool} {q B s : ℕ} (clock : Clock f q B) :
    (Clock f q s ∧ ∀ r<s, ¬ Clock f q r) ↔
      (∀ t, s≤t → t<B → f (t+q)=f t) ∧ (s=0 ∨ f (s-1+q)≠f (s-1)) := by
  constructor
  · rintro ⟨hs,first⟩
    refine ⟨fun t lo _ => hs t lo,?_⟩
    by_cases zero : s=0
    · exact Or.inl zero
    · right
      intro eq
      apply first (s-1) (by omega)
      intro t ht
      by_cases ge : s≤t
      · exact hs t ge
      · exact (show t=s-1 by omega) ▸ eq
  · rintro ⟨window,last⟩
    refine ⟨fun t ht => if h : t<B then window t ht h else clock t (by omega),?_⟩
    intro r hr candidate
    rcases last with h|fail
    · omega
    · exact fail (candidate _ (by omega))

def diagonalGate (j t : ℕ) :=
  gate (D (j+1) t) (D (j+2) t) (D (j+3) t) (D (j+4) t)

/-- Once the predecessor is white and the successor black, this four-cell
gate reports the negated phase of the new diagonal at every settled tick. -/
theorem gate_at_break {j P : ℕ} (ha : EvPer (D j) P) (hg : EvPer (D (j+1)) P)
    (broken : ¬ EvPer (D (j+2)) P) :
    ∃ B, ∀ t≥B, diagonalGate j t = !D (j+2) t ∧
      diagonalGate j (t+P) = !diagonalGate j t := by
  obtain ⟨white,⟨A,anti⟩⟩ := Rule30LeftAntiPeriod.D_evAntiPer_of_not_evPer ha hg broken
  obtain ⟨B,post⟩ := Rule30LeftAntiPeriod.D_post_white_complement white
  obtain ⟨C,pre⟩ := white
  let S := max A (max B C)
  have read (t : ℕ) (ht : S≤t) : diagonalGate j t = !D (j+2) t := by
    unfold diagonalGate gate
    rw [pre t (by dsimp [S] at ht; omega),(post t (by dsimp [S] at ht; omega)).1]
    cases D (j+2) t <;> rfl
  refine ⟨S,fun t ht => ⟨read t ht,?_⟩⟩
  rw [read _ (by omega),read _ ht,anti t (by dsimp [S] at ht; omega)]

theorem pulse_is_diagonal_gate (m k : ℕ) : pulse m k=bit (diagonalGate (depth k) (time m k)) := by
  have eq (s : ℕ) : Rule30Jen.cell (time m k) (site m k+(s:ℤ))=D (depth k+s) (time m k) := by
    unfold D site; congr 1; omega
  unfold pulse diagonalGate
  rw [←eq 1,←eq 2,←eq 3,←eq 4]
  rfl

/-- At a comparison lag divisible by a settled clock, the shorter sufficient
onset applies directly to the actual ray samples. -/
theorem shared_at_improved_onset (m n k u : ℕ) (band : depth k≤6*u)
    (aged : 10*(2^u-1)≤time m k) (lag : ∃ l, time n k=time m k+l*2^u) :
    sample n k=sample m k := by
  obtain ⟨l,eq⟩ := lag
  unfold sample
  rw [eq,periodic_iter (improved_onset u _ band) l _ aged]

/-- For a fixed 2-adic valuation a single diagonal beyond the settled band
and a single onset work simultaneously for every odd multiplier, including
every even-gap source-strip separation having that valuation. -/
theorem odd_family_beyond_band (u : ℕ) :
    ∃ z, 6*u+3<z ∧ z≤2^(2*2^u)+3 ∧ ∃ B, ∀ k t : ℕ, B≤t →
      let q := (2*k+1)*2^u
      (D z t && D z (t+q))=false ∧
        (D z t≠D z (t+q) ∨ D z (t+1)≠D z (t+1+q)) := by
  let P := 2^u
  have pos : 0<P := Nat.two_pow_pos u
  obtain ⟨m,hm,no⟩ := Rule30LeftUnbounded.D_period_unbounded P pos
  obtain ⟨j,hj,ha,hg,broken⟩ := Rule30LeftAntiPeriod.exists_step_break
    (P := fun i => EvPer (D i) P) (D_zero_evper P) (D_one_evper P) no
  have beyond : 6*u<j+2 := by
    by_contra! inside
    exact broken (eventual_cap _ _ inside)
  obtain ⟨A,clock⟩ := (inhibited_period pos ha hg broken).1
  obtain ⟨B,law⟩ := inhibited_lag pos ha hg broken
  refine ⟨j+5,by omega,by dsimp [P] at hm; omega,max A B,?_⟩
  intro k t ht
  dsimp only
  have shift (s : ℕ) (hs : A≤s) : D (j+5) (s+(2*k+1)*P)=D (j+5) (s+P) := by
    rw [show s+(2*k+1)*P=s+P+k*(2*P) by ring]
    exact periodic_iter clock k _ (by omega)
  change (_ && D _ (t+(2*k+1)*P))=false ∧ (_≠D _ (t+(2*k+1)*P) ∨ _≠D _ (t+1+(2*k+1)*P))
  rw [shift t (by omega),shift (t+1) (by omega)]
  exact law _ (by omega)

/-- Every period of a binary tail with dyadic clock 2P and failed half-clock
P is a multiple of 2P. Candidate periods here may have any odd factors. -/
theorem exact_dyadic_clock {f : ℕ → Bool} {u : ℕ}
    (full : EvPer f (2^(u+1))) (half : ¬ EvPer f (2^u)) (q : ℕ) :
    EvPer f q ↔ 2^(u+1) ∣ q := by
  refine ⟨?_,Rule30LeftUnbounded.EvPer.of_dvd full⟩
  rintro ⟨Q,hq⟩
  obtain ⟨A,hp⟩ := full
  let T := max Q A
  let g := fun t : ℕ => f (T+t)
  have shift (p : ℕ) (h : Clock f p T) : Rule30RightPeriods.PerF g p := by
    intro t; dsimp [g]; rw [←Nat.add_assoc,h _ (by omega)]
  have ap := shift _ (fun t ht => hp t (by dsimp [T] at ht; omega))
  have aq := shift _ (fun t ht => hq t (by dsimp [T] at ht; omega))
  let v := Nat.gcd (2^(u+1)) q
  have hv : Rule30RightPeriods.PerF g v := Rule30RightPeriods.PerF.gcd _ _ ap aq
  have ev : EvPer f v := by
    refine ⟨T,fun t ht => ?_⟩
    have h := hv (t-T)
    dsimp [g] at h
    rwa [←Nat.add_assoc,Nat.add_sub_of_le ht] at h
  obtain ⟨k,hk,hvpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_left (2^(u+1)) q)
  change v=2^k at hvpow
  have e : k=u+1 := by
    by_contra ne
    exact half (Rule30LeftUnbounded.EvPer.of_dvd ev (hvpow ▸ Nat.pow_dvd_pow 2 (by omega)))
  rw [←e,←hvpow]
  exact Nat.gcd_dvd_right _ _

theorem inhibited_exact_period {j u : ℕ} (ha : EvPer (D j) (2^u))
    (hg : EvPer (D (j+1)) (2^u)) (broken : ¬ EvPer (D (j+2)) (2^u)) (q : ℕ) :
    EvPer (D (j+5)) q ↔ 2^(u+1) ∣ q := by
  obtain ⟨clock,half⟩ := inhibited_period (Nat.two_pow_pos u) ha hg broken
  apply exact_dyadic_clock _ half
  simpa only [Nat.pow_succ'] using clock


/-- Starting in equal (hence white) inhibited phases, two ticks detect
precisely a transition in the complementary drivers. -/
private theorem inhibitor_two_step (g h : Bool) :
    xor ((!h) && !((!g) && !false)) (h && !(g && !false))=xor g h := by
  cases g <;> cases h <;> rfl

/-- A missed discrepancy has an exact two-tick return law. On agreement at
s+1, the lag discrepancy at s+3 equals the older driver at s. -/
theorem two_tick_return {j P : ℕ} (pos : 0<P) (ha : EvPer (D j) P)
    (hg : EvPer (D (j+1)) P) (broken : ¬ EvPer (D (j+2)) P) :
    ∃ B, ∀ s≥B, D (j+5) (s+1)=D (j+5) (s+1+P) →
      xor (D (j+5) (s+3)) (D (j+5) (s+3+P))=D j s := by
  obtain ⟨white,_,_,⟨A,anti⟩,_,_⟩ :=
    Rule30LeftAntiPeriod.D_twin_antiperiodic_of_not_evPer pos ha hg broken
  obtain ⟨B,inh⟩ := Rule30LeftAntiPeriod.D_post_white_no11 white
  obtain ⟨C,twin⟩ := Rule30LeftAntiPeriod.D_post_white_complement white
  obtain ⟨E,lag⟩ := inhibited_lag pos ha hg broken
  obtain ⟨W,pale⟩ := white
  refine ⟨max A (max B (max C (max E W))),fun s hs equal => ?_⟩
  have disj := (lag (s+1) (by omega)).1
  rw [←equal] at disj
  have z : D (j+5) (s+1)=false := by simpa using disj
  have zp : D (j+5) (s+1+P)=false := equal.symm.trans z
  have next (t : ℕ) (ht : B≤t) := (inh t ht).1
  rw [show s+3+P=(s+2+P)+1 by omega, next (s+2+P) (by omega),
    next (s+2) (by omega),
    show s+2+P=(s+1+P)+1 by omega, next (s+1+P) (by omega),
    next (s+1) (by omega),z,zp,
    show s+1+P+1=s+2+P by omega,anti (s+2) (by omega),anti (s+1) (by omega)]
  simp only [Bool.not_not]
  rw [inhibitor_two_step,(twin s (by omega)).2,(twin (s+1) (by omega)).2,
    D_step j s,pale s (by omega)]
  cases D j s <;> cases D (j+2) s <;> rfl

/-- Perpetual loss on either parity forces the older driving diagonal white
on the opposite parity. This uses exactly two successive samples two ticks apart. -/
theorem erased_phase_constraint {j P : ℕ} (pos : 0<P) (ha : EvPer (D j) P)
    (hg : EvPer (D (j+1)) P) (broken : ¬ EvPer (D (j+2)) P) (r : ℕ)
    (lost : ∃ A, ∀ k≥A, D (j+5) (r+2*k+1)=D (j+5) (r+2*k+1+P)) :
    ∃ B, ∀ k≥B, D j (r+2*k)=false := by
  obtain ⟨A,h⟩ := lost
  obtain ⟨B,ret⟩ := two_tick_return pos ha hg broken
  refine ⟨max A B,fun k hk => ?_⟩
  have hit := ret (r+2*k) (by omega) (h k (by omega))
  have next := h (k+1) (by omega)
  rw [show r+2*(k+1)+1=r+2*k+3 by omega] at next
  rw [next] at hit
  simpa using hit.symm

/-- A period-four inhibition control attains the loss of every even tick.
It satisfies the same anti-phase input and nonlinear inhibition equation. -/
theorem even_sampling_control :
    let g := fun t : ℕ => decide (2≤t%4)
    let z := fun t : ℕ => decide (t%4=1)
    (∀ t, g (t+2)= !g t) ∧
    (∀ t, z (t+1)=(!g t && !z t)) ∧
    (∀ k, z (2*k)=z (2*k+2)) ∧ (∀ k,z (2*k+1)≠z (2*k+3)) := by
  dsimp only
  refine ⟨fun t => ?_,fun t => ?_,fun k => ?_,fun k => ?_⟩
  · by_cases h : 2≤t%4
    · simp [h,show ¬2≤(t+2)%4 by omega]
    · simp [h,show 2≤(t+2)%4 by omega]
  · by_cases h : 2≤t%4
    · simp [h,show (t+1)%4≠1 by omega]
    · by_cases one : t%4=1
      · simp [one,show (t+1)%4≠1 by omega]
      · simp [h,one,show (t+1)%4=1 by omega]
  · simp [show (2*k)%4≠1 by omega,show (2*k+2)%4≠1 by omega]
  · by_cases h : (2*k+1)%4=1
    · simp [h,show (2*k+3)%4≠1 by omega]
    · simp [h,show (2*k+3)%4=1 by omega]


/-- Unit-time frame with offsets increasing to the right of the observed ray. -/
def frame (m h s : ℕ) :=
  Rule30Jen.cell (2*m+2+h) (-(2*(m:ℤ))+(h:ℤ)+(s:ℤ))

theorem frame_step (m h s : ℕ) : frame m (h+1) s =
    xor (frame m h s) (frame m h (s+1) || frame m h (s+2)) := by
  unfold frame
  rw [show 2*m+2+(h+1)=(2*m+2+h)+1 by omega]
  apply cell_succ' <;> omega

def frameError (m n h s : ℕ) := xor (frame m h s) (frame n h s)

/-- The cut need not be settled. This is an exact upper triangular rule with
coefficients taken from the two actual histories, at a common moving offset. -/
theorem frame_error_step (m n h s : ℕ) :
    frameError m n (h+1) s =
    xor (frameError m n h s)
      (xor ((!frame m h (s+2)) && frameError m n h (s+1))
           ((!frame n h (s+1)) && frameError m n h (s+2))) := by
  unfold frameError
  rw [frame_step,frame_step]
  generalize frame m h s=a; generalize frame n h s=b
  generalize frame m h (s+1)=c; generalize frame n h (s+1)=d
  generalize frame m h (s+2)=e; generalize frame n h (s+2)=f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem sample_in_frame (m k : ℕ) : sample m k=bit (frame m (2*k) 0) := by
  unfold sample D frame time depth
  congr 2; omega

def rightDepth (m : ℕ) := 4*m+2

private theorem frame_edge (m h : ℕ) : frame m h (rightDepth m)=true := by
  have eq : -(2*(m:ℤ))+(h:ℤ)+(rightDepth m:ℕ)=((2*m+2+h:ℕ):ℤ)-0 := by unfold rightDepth; omega
  unfold frame; rw [eq]; exact R_zero _

private theorem frame_outside (m h s : ℕ) (hs : rightDepth m<s) : frame m h s=false := by
  apply cell_eq_false_of_gt
  unfold rightDepth at hs; omega

/-- The actual comparison has a permanent unit discrepancy on its outermost
right characteristic and white exterior for every tick. -/
theorem fixed_frame_boundary (m n : ℕ) (lt : m<n) (h : ℕ) :
    frameError m n h (rightDepth n)=true ∧
    ∀ s>rightDepth n, frameError m n h s=false := by
  constructor
  · unfold frameError
    rw [frame_edge n h,frame_outside m h _ (by unfold rightDepth; omega)]; rfl
  · intro s hs
    unfold frameError
    rw [frame_outside n h s hs,frame_outside m h s (by unfold rightDepth at *; omega)]; rfl

/-- The unmatched end of the longer ray is one same-diagonal lag bit. -/
def rightLag (q h t : ℕ) := xor (R h t) (R h (t+q))

private theorem sample_right (m k : ℕ) : sample m k=bit (R (rightDepth m) (time m k)) := by
  unfold sample D R rightDepth time depth
  congr 2; omega

private theorem xor_bit (a b : Bool) : bit (xor a b)=bit a+bit b := by cases a <;> cases b <;> decide
private theorem and_bit (a b : Bool) : bit (a && b)=bit a*bit b := by cases a <;> cases b <;> decide

theorem tail_with_one_residual (m n k : ℕ) (km : k≤m) (mn : m≤n)
    (equal : sample m k=sample n k) :
    strip m k (m-k)+strip n k (n-k) =
      difference m n m + bit (rightLag (2*(n-m)) (rightDepth n) (time n m)) := by
  rw [unequal_tail_flux m n k km mn equal]
  congr 1
  have e := ray_segment n m (n-m)
  rw [Nat.add_sub_of_le mn,sample_right,sample_right] at e
  have time_eq : time n m+2*(n-m)=time n n := by unfold time; omega
  unfold rightLag
  rw [time_eq]
  rw [xor_bit]
  linear_combination -e - CharTwo.add_self_eq_zero (bit (R (rightDepth n) (time n m)))

/-- The residual has a one-tick triangular recurrence even though the two
endpoints are sampled every two ticks on a ray. -/
theorem right_lag_step (q h t : ℕ) :
    rightLag q (h+2) (t+1) =
      xor (rightLag q (h+2) t)
        (xor ((!R h t) && rightLag q (h+1) t)
             ((!R (h+1) (t+q)) && rightLag q h t)) := by
  unfold rightLag
  rw [show t+1+q=(t+q)+1 by omega,R_step,R_step]
  generalize R (h+2) t=a; generalize R (h+2) (t+q)=b
  generalize R (h+1) t=c; generalize R (h+1) (t+q)=d
  generalize R h t=e; generalize R h (t+q)=f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem right_lag_settled_band {u q h : ℕ} (div : 2^u ∣ q) (band : h≤u) (t : ℕ) :
    rightLag q h t=false := by
  obtain ⟨k,hk⟩ := (Nat.pow_dvd_pow 2 band).trans div
  have per : Clock (R h) (2^h) 0 := fun t _ => R_periodic h t
  unfold rightLag
  rw [hk,Nat.mul_comm (2^h),periodic_iter per k t (by omega)]
  simp

/-- At age zero the residual's initial data vanish beyond 2q and the site
2q is black. Combined with the settled band this confines all nonzero input. -/
theorem right_lag_packet (q : ℕ) (pos : 0<q) :
    rightLag q (2*q) 0=true ∧ ∀ h>2*q, rightLag q h 0=false := by
  have white (h : ℕ) (hp : 0<h) : R h 0=false := by
    unfold R
    apply Rule30Jen.cell_eq_false_of_lt
    omega
  constructor
  · have edge : R (2*q) q = true := by
      unfold R
      rw [show (q:ℤ)-(2*q:ℕ)= -(q:ℤ) by omega]
      exact Rule30Jen.cell_left_edge q
    unfold rightLag
    rw [white _ (by omega),Nat.zero_add,edge]; rfl
  · intro h hh
    have out : R h q=false := by
      unfold R
      apply Rule30Jen.cell_eq_false_of_lt
      omega
    unfold rightLag
    rw [white _ (by omega),Nat.zero_add,out]; rfl

private theorem packed_sample (m k : ℕ) :
    sample m k=bit ((Rule30Window.row (time m k) (time m k)).testBit (depth k)) := by
  rw [Rule30Window.row_testBit _ _ le_rfl]
  rfl

/-- Three exact probes distinguish local cancellation, the overlapping
endpoint and the single residual. The third is the first off-diagonal
even-gap comparison on exponents 8,10,12. -/
theorem endpoint_controls :
    (sample 132 132=0 ∧ sample 324 132=0 ∧ sample 324 324=1) ∧
    (sample 516 516=0 ∧ sample 1284 516=1 ∧ sample 1284 1284=0) ∧
    (sample 1092 324=1 ∧ sample 1092 1092=1) := by
  simp only [packed_sample]
  decide +kernel

/-- The transfer coefficient from initial right depth a to depth h at time t.
The threshold removes a band known to have zero lag discrepancy. -/
def packetWeight (q u a : ℕ) : ℕ → ℕ → F
  | 0,h => if a=h then 1 else 0
  | t+1,h => if h≤u then 0 else
      packetWeight q u a t h +
      bit (!R (h-2) t) * packetWeight q u a t (h-1) +
      bit (!R (h-1) (t+q)) * packetWeight q u a t (h-2)

/-- All contributions to the single residual are read from a finite interval
of the actual age-q row. The mask is computed along the two actual histories. -/
theorem residual_from_packet (u q : ℕ) (positive : 0<q) (one : 1≤u) (div : 2^u ∣ q)
    (t h : ℕ) :
    bit (rightLag q h t)= ∑ a ∈ Finset.Ioc u (2*q),
      packetWeight q u a t h * bit (rightLag q a 0) := by
  induction t generalizing h with
  | zero =>
    simp only [packetWeight,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_Ioc]
    by_cases inside : u<h ∧ h≤2*q
    · simp [inside]
    · rw [ite_eq_right inside]
      by_cases band : h≤u
      · rw [right_lag_settled_band div band]; rfl
      · rw [(right_lag_packet q positive).2 _ (by omega)]; rfl
  | succ t ih =>
    by_cases band : h≤u
    · simp [packetWeight,band,right_lag_settled_band div band,bit]
    · obtain ⟨i,rfl⟩ : ∃ i,h=i+2 := ⟨h-2,by omega⟩
      rw [right_lag_step,xor_bit,xor_bit,and_bit,and_bit,ih (i+2),ih (i+1),ih i]
      simp only [packetWeight,ite_eq_right band,Nat.add_sub_cancel,show i+2-1=i+1 by omega,
        add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
      ring

private theorem residual_endpoints (n m : ℕ) (mn : m≤n) :
    bit (rightLag (2*(n-m)) (rightDepth n) (time n m))=sample n m+sample n n := by
  rw [sample_right,sample_right,rightLag,xor_bit,show time n m+2*(n-m)=time n n by unfold time; omega]

/-- Identical lag, seed, outer boundary and initial packet. Merely changing
the admissible observation from (8,10,12) to (10,10,12) changes the residual. -/
theorem same_packet_opposite_readings :
    bit (rightLag 1536 (rightDepth 1092) (time 1092 324))=0 ∧
    bit (rightLag 1536 (rightDepth 1284) (time 1284 516))=1 := by
  obtain ⟨_,⟨_,bridge,last⟩,⟨bridge',last'⟩⟩ := endpoint_controls
  constructor
  · rw [show 1536=2*(1092-324) by decide,residual_endpoints _ _ (by decide),bridge',last']
    decide
  · rw [show 1536=2*(1284-516) by decide,residual_endpoints _ _ (by decide),bridge,last]
    decide

/-- Shifting the long ray by the length difference exactly aligns space at
every unit tick. The two age arguments then differ by one fixed temporal lag. -/
theorem align_endpoints (m n h s : ℕ) (mn : m≤n) :
    frame n (h+2*(n-m)) s =
      Rule30Jen.cell (2*m+2+h+4*(n-m)) (-(2*(m:ℤ))+(h:ℤ)+(s:ℤ)) := by
  unfold frame
  congr 1 <;> omega

/-- After aligning the two ends, the unmatched term moves to the cut. Both
remaining sums have the same length and their terms are at the same places. -/
theorem end_aligned_parity (m n k : ℕ) (km : k≤m) (mn : m≤n)
    (equal : sample m k=sample n k) :
    strip m k (m-k)+strip n k (n-k) =
      (sample m k+sample n (k+(n-m))) +
      (strip m k (m-k)+strip n (k+(n-m)) (m-k)) := by
  have whole := ray_segment n k (n-k)
  have part := ray_segment n (k+(n-m)) (m-k)
  rw [Nat.add_sub_of_le (km.trans mn),←equal] at whole
  rw [show k+(n-m)+(m-k)=n by omega] at part
  linear_combination -whole + part - CharTwo.add_self_eq_zero (sample m k)

end Rule30Submission.DiagonalRefinement
