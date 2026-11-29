import PulseOrder

namespace Rule30Submission.KickAges
open Ruliology.CellularAutomata Rule30GateTrap Rule30PeriodTwoSideways Rule30ZeroBoundary
open Rule30Submission.PulseOrder

private def gap (s : Nat) : Nat := if u empty (s+3) then 3 else 5

private theorem gap_pos (s : Nat) : 0 < gap s := by
  unfold gap
  split <;> decide

private theorem next (s : Nat) (hs : 146 ≤ s) (on : u empty s = true) :
    u empty (s+gap s)=true ∧ ∀ j, 0<j → j<gap s → u empty (s+j)=false := by
  rcases u_empty_gaps s hs on with ⟨a,b,c⟩ | ⟨a,b,c,d,e⟩
  · have size : gap s=3 := by simp [gap,c]
    rw [size]
    refine ⟨c,fun j lo hi => ?_⟩
    have one : j=1 ∨ j=2 := by omega
    rcases one with rfl | rfl
    · exact a
    · exact b
  · have size : gap s=5 := by simp [gap,c]
    rw [size]
    refine ⟨e,fun j lo hi => ?_⟩
    have one : j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases one with rfl | rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
    · exact d

/-- Successive black readings of the empty east, beginning at the first
return after the known trap entry at white sample 146. -/
def age : Nat → Nat
  | 0 => 146 + gap 146
  | n+1 => age n + gap (age n)

private theorem late (n : Nat) : 146 < age n := by
  induction n with
  | zero => change 146 < 146 + gap 146; have := gap_pos 146; omega
  | succ n ih => change 146 < age n + gap (age n); omega

theorem strict : StrictMono age := strictMono_nat_of_lt_succ fun n => by
  change age n < age n + gap (age n)
  have := gap_pos (age n)
  omega

private theorem pulse (n : Nat) : u empty (age n)=true := by
  induction n with
  | zero => exact (next 146 (by decide) u_empty_146).1
  | succ n ih => exact (next (age n) (late n).le ih).1

private theorem bracket (m : Nat) :
    ∃ n, age n ≤ age 0+m ∧ age 0+m < age (n+1) := by
  induction m with
  | zero => exact ⟨0,by omega,by simpa using strict (Nat.lt_succ_self 0)⟩
  | succ m ih =>
    obtain ⟨n,lo,hi⟩ := ih
    by_cases h : age 0 + (m+1) < age (n+1)
    · exact ⟨n,by omega,h⟩
    · have more : age (n+1) < age (n+1+1) := strict (by omega)
      exact ⟨n+1,by omega,by omega⟩

theorem exhaustive (s : Nat) (hs : age 0 ≤ s) :
    u empty s=true ↔ ∃ n, age n=s := by
  constructor
  · intro on
    obtain ⟨n,lo,hi⟩ := bracket (s-age 0)
    rw [show age 0+(s-age 0)=s by omega] at lo hi
    refine ⟨n,?_⟩
    by_contra h
    change s < age n + gap (age n) at hi
    have off := (next (age n) (late n).le (pulse n)).2 (s-age n) (by omega) (by omega)
    rw [show age n+(s-age n)=s by omega,on] at off
    contradiction
  · rintro ⟨n,rfl⟩
    exact pulse n

/-- A period in kick number of the physical fifth-site readings of the
empty east forces infinite support on a single reconstructed western row.
The displayed ordinary period is the elapsed number of white samples. -/
theorem empty_return_order (N p : Nat) (hp : 0<p)
    (order : ∀ n, N≤n → fifth empty (age (n+p))=fifth empty (age n)) :
    0 < age (N+p)-age N ∧
      (∀ t, age N ≤ t → u empty (t+(age (N+p)-age N))=u empty t) ∧
      ¬ FinSupp (Psi empty) :=
  physical_order empty age strict exhaustive 146 N p entry_empty (late N) hp order

end Rule30Submission.KickAges
