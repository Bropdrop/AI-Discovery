import EmptyWindows

namespace Rule30Submission.RestrictedObserver
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EmptyReturnFront Rule30Submission.EmptyWindow

private noncomputable def squares (n : Nat) : Bool := by
  classical exact decide (∃ j : Nat, n = j*j)

private theorem squares_nonperiodic : ¬EventuallyPeriodic squares := by
  rintro ⟨T,P,hp,period⟩
  let n := T+P+1
  have above : T ≤ n*n := by
    have h : 1 ≤ n := by dsimp [n]; omega
    have grow := Nat.mul_le_mul_left n h
    simp only [Nat.mul_one] at grow
    dsimp [n] at grow ⊢
    omega
  have one : squares (n*n) = true := by classical simpa [squares] using (show ∃ j : Nat, n*n=j*j from ⟨n,rfl⟩)
  have same := (period (n*n) above).trans one
  classical
  obtain ⟨m,eq⟩ : ∃ j : Nat, n*n+P=j*j := by simpa [squares] using same
  by_cases small : m ≤ n
  · have bounds := Nat.mul_le_mul small small
    omega
  · have bounds := Nat.mul_le_mul (show n+1 ≤ m by omega) (show n+1 ≤ m by omega)
    have below : n*n+P < (n+1)*(n+1) := by dsimp [n]; nlinarith
    omega

/-- One mandatory black every six ticks, with optional square-indexed insertions
at the midpoint. Every black is followed by two whites. -/
private noncomputable def clock (t : Nat) :=
  if t%6=0 then true else if t%6=3 then squares (t/6) else false

private theorem optional (n : Nat) : clock (6*n+3) = squares n := by
  have mod : (6*n+3)%6=3 := by omega
  have div : (6*n+3)/6=n := by omega
  simp [clock,mod,div]

private theorem clock_nonperiodic : ¬EventuallyPeriodic clock := by
  rintro ⟨T,P,hp,h⟩
  apply squares_nonperiodic
  refine ⟨T,P,hp,?_⟩
  intro n hn
  have repeats (j : Nat) : clock (6*n+3+j*P) = clock (6*n+3) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul j P,←Nat.add_assoc,h _ (by omega),ih]
  have sixth := repeats 6
  rw [show 6*n+3+6*P=6*(n+P)+3 by omega,optional,optional] at sixth
  exact sixth

private theorem two_white (t : Nat) (black : clock t = true) :
    clock (t+1)=false ∧ clock (t+2)=false := by
  have res : t%6=0 ∨ t%6=3 := by
    by_contra! other
    simp [clock,other.1,other.2] at black
  simp [clock,show (t+1)%6≠0 by omega,show (t+1)%6≠3 by omega,
    show (t+2)%6≠0 by omega,show (t+2)%6≠3 by omega]

/-- A full-line Rule 30 control. It has a genuinely nonperiodic center, a black
at every sixth tick, and exactly matching west/00 parities on every even
selection of black visits (pointwise the two readings are complements).
The starting configuration has an all-white right half and may extend to the left. -/
theorem nonperiodic_control :
    ∃ x : Row, (∀ p : Int, 1 ≤ p → x p = false) ∧
      ¬EventuallyPeriodic (fun t => evol x t 0) ∧
      (∀ n, evol x (6*n) 0 = true) ∧
      ∀ t, evol x t 0 = true → evol x (t+1) 0 = false ∧ evol x (t+2) 0 = false ∧
        evol x t (-2) = !mark (evol x t) := by
  let x := conf (fun _ => false) clock
  obtain ⟨right,trace⟩ := realize (fun _ => false) clock
  change ∀ t, evol x t 0 = clock t at trace
  refine ⟨x,right,?_,?_,?_⟩
  · simpa only [trace] using clock_nonperiodic
  · intro n
    rw [trace]
    simp [clock]
  · intro t ht
    obtain ⟨c₁,c₂⟩ := two_white t ((trace t).symm.trans ht)
    have n₁ := (trace (t+1)).trans c₁
    have n₂ := (trace (t+2)).trans c₂
    have localID := ledger (evol x t) ht n₁
    change evol x (t+2) 0 = _ at localID
    rw [n₂] at localID
    refine ⟨n₁,n₂,?_⟩
    revert localID
    cases evol x t (-2) <;> cases mark (evol x t) <;> decide

end Rule30Submission.RestrictedObserver
