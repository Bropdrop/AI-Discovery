import Edge
namespace Rule30Submission.MaskBarriers
open Ruliology.CellularAutomata Rule30Diagonals Rule30LeftReset
open Rule30Submission.GlobalRank Rule30Submission.DiagonalRefinement

/-- A unit input cannot travel more than two right-depth coordinates per tick. -/
theorem outside (q u a t h : ℕ) (far : a+2*t<h) : packetWeight q u a t h=0 := by
  induction t generalizing h with
  | zero => simp [packetWeight,show a≠h by omega]
  | succ t ih =>
    simp [packetWeight,ih h (by omega),ih (h-1) (by omega),ih (h-2) (by omega)]

/-- At maximal speed only one path survives algebraically. Its multiplier is
the complement of the actual predecessor diagonal at that tick. -/
theorem extreme_step (q u j t : ℕ) (room : j+u+1<2*q) :
    let a := 2*q-(j+1)
    packetWeight q u a (t+1) (a+2*(t+1)) =
      bit (!D j (t+q)) * packetWeight q u a t (a+2*t) := by
  dsimp only
  let a := 2*q-(j+1)
  change packetWeight q u a (t+1) (a+2*(t+1))=_
  have big : u<a+2*(t+1) := by dsimp [a]; omega
  simp only [packetWeight,ite_eq_right (by omega : ¬a+2*(t+1)≤u),
    outside q u a t _ (by omega : a+2*t<a+2*(t+1)),
    outside q u a t _ (by omega : a+2*t<a+2*(t+1)-1),mul_zero,zero_add]
  have pos : j+1≤2*q := by omega
  have eq : R (a+2*(t+1)-1) (t+q)=D j (t+q) := by
    unfold R D; dsimp [a]; congr 1; omega
  rw [eq,show a+2*(t+1)-2=a+2*t by omega]

theorem extreme_iff (q u j t : ℕ) (room : j+u+1<2*q) :
    let a := 2*q-(j+1)
    packetWeight q u a t (a+2*t)=1 ↔ ∀ s<t, D j (s+q)=false := by
  dsimp only
  induction t with
  | zero => simp [packetWeight]
  | succ t ih =>
    rw [extreme_step q u j t room]
    cases flag : D j (t+q)
    · simp only [Bool.not_false,bit,ite_true,one_mul,ih]
      constructor
      · intro h s hs
        by_cases eq : s=t
        · simpa [eq] using flag
        · exact h s (by omega)
      · intro h s hs; exact h s (by omega)
    · simp [bit]
      exact ⟨t,le_rfl,flag⟩

theorem arbitrarily_deep_barriers (N : ℕ) :
    ∃ j>N, ∃ B, ∀ q≥B, ∀ u, j+u+1<2*q → ∀ t,
      packetWeight q u (2*q-(j+1)) t (2*q-(j+1)+2*t)=1 := by
  obtain ⟨j,hj,B,white⟩ := Rule30LeftUnbounded.D_infinitely_many_white N
  exact ⟨j,hj,B,fun q hq u room t => (extreme_iff q u j t room).2
    (fun s _ => white _ (by omega))⟩

/-- At offset eight the singleton supplies a permanent leading coefficient. -/
theorem eighth_barrier (q u t : ℕ) (aged : 7≤q) (room : 7+u+1<2*q) :
    packetWeight q u (2*q-8) t (2*q-8+2*t)=1 :=
  (extreme_iff q u 7 t room).2 (fun s _ => Rule30WhiteSpacing.D_seven_eq_false _ (by omega))


/-- Truncated transpose on offsets 4..8, after the mask is supported at
offsets at most eight. Its low four coefficients do not feed back upward. -/
abbrev High := Bool × Bool × Bool × Bool × Bool

def pullHigh (b : Bool) (x : High) : High :=
  let (a,c,d,e,f) := x
  (xor ((!b) && a) (xor c d),xor d e,xor ((!b) && d) (xor e f),xor ((!b) && e) f,f)

def pulls : ℕ → Bool → High → High
  | 0,_,x => x
  | k+1,b,x => pulls k (!b) (pullHigh b x)

theorem six_step_test (a c d e f b : Bool) :
    (pulls 6 b (a,c,d,e,f)=(false,false,false,false,false)) ↔ f=false := by
  cases a <;> cases c <;> cases d <;> cases e <;> cases f <;> cases b <;> decide

theorem five_insufficient :
    ∃ a c d e, pulls 5 false (a,c,d,e,false)≠(false,false,false,false,false) := by decide


def barrierMinor {n : ℕ} (j : Fin n → ℕ) (q u t : ℕ) : Matrix (Fin n) (Fin n) F :=
  fun i k => packetWeight q u (2*q-(j k+1)) t (2*q-(j i+1)+2*t)

theorem barrier_determinant {n : ℕ} (j : Fin n → ℕ) (order : StrictMono j) (q u t : ℕ)
    (room : ∀ i,j i+u+1<2*q) (white : ∀ i s, s<t → D (j i) (s+q)=false) :
    (barrierMinor j q u t).det=1 := by
  have lower : (barrierMinor j q u t).IsLowerTriangular := by
    intro i k h
    apply outside
    have lt : j i < j k := order h
    have ri := room i
    have rk := room k
    omega
  rw [Matrix.det_of_isLowerTriangular _ lower]
  have diag (i : Fin n) : barrierMinor j q u t i i=1 :=
    (extreme_iff q u (j i) t (room i)).2 (white i)
  simp [diag]

/-- In the actual first unmatched block, count paths by the number of
zero-, one- and two-depth moves. Their speed deficit is independent of p. -/
theorem source_path_deficit (a m p n₀ n₁ n₂ : ℕ)
    (ticks : n₀+n₁+n₂=Rule30Submission.NonlinearParity.time p m)
    (arrives : a+n₁+2*n₂=Rule30Submission.DiagonalRefinement.rightDepth p) :
    2*n₀+n₁=a+4*m+2 := by
  unfold Rule30Submission.NonlinearParity.time at ticks
  unfold Rule30Submission.DiagonalRefinement.rightDepth at arrives
  omega

end Rule30Submission.MaskBarriers
