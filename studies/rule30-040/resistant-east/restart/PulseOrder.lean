import PulsePair
import Mathlib.Tactic

namespace Rule30Submission.PulseOrder
open Ruliology.CellularAutomata Rule30Jen Rule30GateTrap Rule30PeriodTwoSideways Rule30Realization Rule30ZeroBoundary

/-- An exact event enumeration transfers a period of successive gap lengths to
ordinary time. The time period is the elapsed length of an entire gap cycle. -/
theorem from_gaps (f : Nat → Bool) (K : Nat → Nat) (increasing : StrictMono K)
    (events : ∀ s, K 0 ≤ s → (f s=true ↔ ∃ n, K n=s))
    (N p : Nat) (positive : 0<p)
    (gaps : ∀ n, N≤n → K (n+p+1)-K (n+p) = K (n+1)-K n) :
    0<K (N+p)-K N ∧ ∀ t, K N≤t → f (t+(K (N+p)-K N))=f t := by
  let D := K (N+p)-K N
  have gt := increasing (show N < N+p by omega)
  have first : K (N+p) = K N + D := by dsimp [D]; omega
  have shift (n : Nat) (hn : N≤n) : K (n+p) = K n + D := by
    induction n, hn using Nat.le_induction with
    | base => exact first
    | succ n hn ih =>
      have g := gaps n hn
      have h₁ : K n < K (n+1) := increasing (Nat.lt_succ_self n)
      have h₂ : K (n+p) < K (n+p+1) := increasing (Nat.lt_succ_self (n+p))
      rw [show n+1+p=n+p+1 by omega]
      omega
  refine ⟨by omega,?_⟩
  intro t ht
  change f (t+D)=f t
  have t₀ := (increasing.monotone (Nat.zero_le N)).trans ht
  have agree : f (t+D)=true ↔ f t=true := by
    rw [events (t+D) (by omega), events t t₀]
    constructor
    · rintro ⟨m,hm⟩
      have big : N+p≤m := increasing.le_iff_le.mp (by omega)
      have idx : m-p+p=m := by omega
      have equal := shift (m-p) (by omega)
      rw [idx] at equal
      exact ⟨m-p,by omega⟩
    · rintro ⟨n,hn⟩
      have big : N≤n := increasing.le_iff_le.mp (by omega)
      exact ⟨n+p,by rw [shift n big,hn]⟩
  cases e : f (t+D) <;> cases g : f t <;> simp_all

/-- The fifth physical bit in the six-cell eastern word at a kick. -/
def fifth (R : Nat → Bool) (s : Nat) :=
  ((win R (2*s+1)).take 6).getD 4 false

/-- Late in the trap the physical bit determines the next gap of any exact
kick enumeration. Completeness of the enumeration prevents skipped kicks. -/
theorem gap_length (R : Nat → Bool) (K : Nat → Nat) (increasing : StrictMono K)
    (events : ∀ s, K 0≤s → (u R s=true ↔ ∃ n, K n=s))
    (start n : Nat) (entry : win R (2*start+1) ∈ trap) (late : start<K n) :
    K (n+1)-K n = if fifth R (K n) then 3 else 5 := by
  have on (j : Nat) : u R (K j)=true :=
    (events _ (increasing.monotone (Nat.zero_le _))).mpr ⟨j,rfl⟩
  have next_le (t : Nat) (ht : K n<t) (yes : u R t=true) : K (n+1)≤t := by
    obtain ⟨j,rfl⟩ := (events _ ((increasing.monotone (Nat.zero_le n)).trans (Nat.le_of_lt ht))).mp yes
    exact increasing.monotone (increasing.lt_iff_lt.mp ht)
  have avoid (t : Nat) (no : u R t=false) : K (n+1)≠t := by
    intro eq
    have h := on (n+1)
    rw [eq,no] at h
    contradiction
  obtain ⟨pat,d1,d2,tail⟩ := PulsePair.at_kick R start (K n) entry late (on n)
  have bit : fifth R (K n)=u R (K n+3) := by
    unfold fifth
    rw [pat]
    cases u R (K n+3) <;> rfl
  have gt : K n < K (n+1) := increasing (Nat.lt_succ_self n)
  have a := avoid _ d1
  have b := avoid _ d2
  rw [bit]
  cases e : u R (K n+3) with
  | true =>
    have bound := next_le _ (by omega) e
    simp; omega
  | false =>
    obtain ⟨d4,d5⟩ := tail e
    have c := avoid _ e
    have d := avoid _ d4
    have bound := next_le _ (by omega) d5
    simp; omega

/-- If the fifth eastern cell is eventually periodic *on kick indices*, the
sampled gate has the displayed ordinary period and the reconstructed western
initial half has infinite support. -/
theorem physical_order (R : Nat → Bool) (K : Nat → Nat) (increasing : StrictMono K)
    (events : ∀ s, K 0≤s → (u R s=true ↔ ∃ n, K n=s))
    (start N p : Nat) (entry : win R (2*start+1) ∈ trap) (late : start<K N)
    (positive : 0<p) (order : ∀ n, N≤n → fifth R (K (n+p))=fifth R (K n)) :
    0<K (N+p)-K N ∧
    (∀ t, K N≤t → u R (t+(K (N+p)-K N))=u R t) ∧ ¬ FinSupp (Psi R) := by
  have gap (n : Nat) (hn : N≤n) := gap_length R K increasing events start n entry
    (late.trans_le (increasing.monotone hn))
  obtain ⟨hp,per⟩ := from_gaps (u R) K increasing events N p positive (fun n hn => by
    rw [gap (n+p) (by omega), gap n hn, order n hn])
  exact ⟨hp,per,not_finSupp_Psi_of_eventuallyPeriodic R ⟨K N,_,hp,per⟩⟩

end Rule30Submission.PulseOrder
