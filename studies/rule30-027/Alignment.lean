import PhysicalBand
import Mathlib.Data.Nat.Factorization.Basic

namespace Rule30Submission.Alignment
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Diamond
open Rule30Submission.PhysicalBand

private theorem append_band (k a b : Nat) :
    band k (a+b) = fun t => add (band k a t) (band (k+a) b t) := by
  funext t x
  rw [add,band_site,band_site,band_site]
  split_ifs <;> simp_all <;> omega

private theorem quiet (d t : Nat) (x : Int) : response (fun _ _ => false) d t x=false := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more d ih jh => simp [response,ih,jh]

-- Width zero has no usable physical light cone, although every power of two divides zero.
theorem many_blocks (k m d : Nat) (large : 528≤k) (pos : 0<d)
    (phase : m=0 ∨ 2^(18+k+64*m)∣d) : response (band k (64*m)) d (18+d) 0=false := by
  induction m with
  | zero => exact quiet d (18+d) 0
  | succ m ih =>
    have hd : 2^(18+k+64*(m+1))∣d := phase.resolve_left (by omega)
    have pow_le := Nat.le_of_dvd pos hd
    have wide : k+64*(m+1)<d := by have h : 18+k+64*(m+1)<2^(18+k+64*(m+1)) := Nat.lt_two_pow_self; omega
    have sub := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 18+k+64*m≤18+k+64*(m+1))) hd
    have phase' : 2^(19+(k+64*m)+63)∣d := by
      exact Eq.mp (congrArg (fun e : Nat => 2^e∣d) (show 18+k+64*(m+1)=19+(k+64*m)+63 by omega)) hd
    have next := physical_zero (k+64*m) d (by omega) (by omega) phase'
    rw [show 64*(m+1)=64*m+64 by omega,append_band k (64*m) 64,Region.linear,ih (Or.inr sub),next]
    rfl

def capacity (k d : Nat) := (d.factorization 2-(18+k))/64

theorem capacity_exact (k m d : Nat) (pos : 0<d) (nonempty : 0<m) :
    2^(18+k+64*m)∣d ↔ m≤capacity k d := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
  unfold capacity
  omega

theorem maximal_deletion (k d : Nat) (large : 528≤k) (pos : 0<d) :
    response (removed k (64*capacity k d)) d (18+d) 0=bonds d (18+d) 0 := by
  have exactPhase : capacity k d=0 ∨ 2^(18+k+64*capacity k d)∣d := by
    by_cases zero : capacity k d=0
    · exact Or.inl zero
    · exact Or.inr ((capacity_exact _ _ _ pos (by omega)).mpr le_rfl)
  have actual (n t : Nat) : response Q n t 0=bonds n t 0 := by
    induction n using Nat.twoStepInduction generalizing t with
    | zero => rfl
    | one => rfl
    | more j ih jh => simp [response,bonds,ih,jh]
  unfold removed
  rw [Region.linear,many_blocks _ _ _ large pos exactPhase,Bool.xor_false,actual]

theorem progression_indices (e K n : Nat) (base : 0<K) (idx : 0<n) :
    2^e∣K*n ↔ 2^(e-K.factorization 2)∣n := by
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) (by omega)),
    Nat.prime_two.pow_dvd_iff_le_factorization (by omega),Nat.factorization_mul (by omega) (by omega),
    Finsupp.add_apply]
  omega

theorem last_depth_le_log (k m d : Nat) (pos : 0<d) (nonempty : 0<m) (usable : m≤capacity k d) :
    18+k+64*m≤d.log2 := by
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_of_dvd pos ((capacity_exact k m d pos nonempty).mpr usable))

-- No obstruction from the odd factor of a period progression: the exact
-- prescribed clock valuation is attained at arbitrarily late multiples of K.
theorem realize (K e T : Nat) (pos : 0<K) (large : K.factorization 2≤e) :
    ∃ d≥T, K∣d ∧ d.factorization 2=e := by
  let f := 2^(e-K.factorization 2)
  let g := 2*T+1
  have fp : 0<f := Nat.two_pow_pos _
  have gp : 0<g := by dsimp [g]; omega
  have prod : 0<K*f := Nat.mul_pos pos fp
  refine ⟨K*f*g,?_,⟨f*g,Nat.mul_assoc ..⟩,?_⟩
  · have x : g≤K*f*g := by simpa using Nat.mul_le_mul_right g (show 1≤K*f by omega)
    dsimp [g] at *; omega
  · have odd : g.factorization 2=0 :=
      (Nat.factorization_eq_zero_iff_remainder T Nat.prime_two (by decide : (1:Nat)≠0)).mp (by decide)
    rw [Nat.factorization_mul (by omega : K*f≠0) (by omega : g≠0),Finsupp.add_apply,odd,
      Nat.factorization_mul (by omega : K≠0) (by omega : f≠0),Finsupp.add_apply,
      show f.factorization 2=e-K.factorization 2 from Nat.factorization_pow_self Nat.prime_two]
    omega

private theorem square_le (n : Nat) (h : 4≤n) : n*n≤2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [Nat.pow_succ]; nlinarith

-- Along every sequence of growing widths the proportion reached by this
-- certificate tends to zero: any prescribed ratio eventually works.
theorem relative_limit (M k m d : Nat) (large : 528≤k) (pos : 0<d)
    (nonempty : 0<m) (usable : m≤capacity k d) (wide : M*M≤d) :
    M*(18+k+64*m)≤d := by
  let e := 18+k+64*m
  have ret : 2^e≤d := Nat.le_of_dvd pos ((capacity_exact k m d pos nonempty).mpr usable)
  change M*e≤d
  rcases le_total M e with h|h
  · exact (Nat.mul_le_mul_right e h).trans ((square_le e (by dsimp [e]; omega)).trans ret)
  · exact (Nat.mul_le_mul_left M h).trans wide

end Rule30Submission.Alignment

