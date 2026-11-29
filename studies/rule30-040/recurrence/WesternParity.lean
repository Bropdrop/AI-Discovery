import CorrelatedWindows

namespace Rule30Submission.WesternParity
open Ruliology.CellularAutomata Rule30Jen CorrelatedWindows

/-- A finite coloring of arbitrarily late events retains arbitrarily late events
in at least one fixed color. -/
theorem frequent_fin_color {q : Nat} (color : Nat → Fin q) (hit : Nat → Prop)
    (freq : ∀ K, ∃ t, K ≤ t ∧ hit t) :
    ∃ r : Fin q, ∀ K, ∃ t, K ≤ t ∧ hit t ∧ color t = r := by
  classical
  by_contra! stop
  choose cutoff bounded using stop
  obtain ⟨t,ht,hits⟩ := freq (∑ r, cutoff r)
  have base : cutoff (color t) ≤ ∑ r, cutoff r :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (color t))
  exact bounded (color t) t (base.trans ht) hits rfl

/-- A nonperiodic stream has a nonperiodic component at every fixed stride. -/
theorem phase (f : Nat → Bool) (P : Nat) (hp : 0 < P) (nonper : ¬ EventuallyPeriodic f) :
    ∃ r : Fin P, ¬ EventuallyPeriodic (fun k => f (r.val+k*P)) := by
  classical
  by_contra! allper
  choose T q positive fixed using allper
  let U := ∑ r, T r
  let Q := ∏ r, q r
  have hQ : 0 < Q := Finset.prod_pos fun r _ => positive r
  apply nonper
  refine ⟨U*P,Q*P,Nat.mul_pos hQ hp,?_⟩
  intro t ht
  let r : Fin P := ⟨t%P,Nat.mod_lt _ hp⟩
  let k := t/P
  have tk : r.val+k*P=t := Nat.mod_add_div' _ _
  have t0 : U ≤ k := (Nat.le_div_iff_mul_le hp).mpr ht
  have ti : T r ≤ k := le_trans (Finset.single_le_sum (f:=T) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)) t0
  have dvd : q r ∣ Q := Finset.dvd_prod_of_mem q (Finset.mem_univ r)
  obtain ⟨m,hm⟩ := dvd
  have eq := periodic_mul (f:=fun k => f (r.val+k*P)) (fixed r) m k ti
  have ex : r.val+(k+m*q r)*P=t+Q*P := by
    rw [Nat.add_mul,←Nat.add_assoc,tk,Nat.mul_comm m,←hm]
  simpa only [ex,tk] using eq

/-- Under a center clock, a single phase works for every positive block length.
Arbitrarily late on that phase, overlapping block parities of column -2 differ.
Each Boolean parity is also realized arbitrarily late on that same phase. -/
theorem common_phase (T P : Nat) (hp : 0 < P)
    (clock : ∀ t, T ≤ t → cell (t+P) 0 = cell t 0) :
    ∃ r : Fin P, ∀ n, 0 < n →
      (∀ K, ∃ k, K ≤ k ∧
        block (fun t => cell t (-2)) P (r.val+k*P) n ≠
          block (fun t => cell t (-2)) P (r.val+(k+1)*P) n) ∧
      (∀ v : Bool, ∀ K, ∃ k, K ≤ k ∧ block (fun t => cell t (-2)) P (r.val+k*P) n = v) := by
  let f := fun t => cell t (-2)
  have nonper : ¬ EventuallyPeriodic f := fun h =>
    jen (-2) 0 (by decide) ⟨h,T,P,hp,clock⟩
  obtain ⟨r,bad⟩ := phase f P hp nonper
  refine ⟨r,?_⟩
  intro n hn
  have changes (K : Nat) : ∃ k, K ≤ k ∧ block f P (r.val+k*P) n ≠ block f P (r.val+(k+1)*P) n := by
    by_contra! fixed
    apply bad
    refine ⟨K,n,hn,?_⟩
    intro k hk
    have sl := slide f P (r.val+k*P) n
    rw [show r.val+k*P+P=r.val+(k+1)*P by rw [Nat.succ_mul]; omega, fixed k hk] at sl
    have same := (by decide : ∀ x y z : Bool, xor x x = xor y z → z=y) _ _ _ sl
    simpa only [Nat.add_mul,Nat.add_assoc] using same
  refine ⟨changes,?_⟩
  intro v K
  obtain ⟨k,hk,hne⟩ := changes K
  by_cases hv : block f P (r.val+k*P) n = v
  · exact ⟨k,hk,hv⟩
  · exact ⟨k+1,by omega,(by decide : ∀ x y v : Bool, x≠y → x≠v → y=v) _ _ _ hne hv⟩

end Rule30Submission.WesternParity
