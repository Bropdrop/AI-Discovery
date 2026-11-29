import R037

namespace Rule30Submission.RingGlue
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private theorem propagate (v : Int → Bool) (p : Nat)
    (base : ∀ i : Int, v (i+p)=v i) (t : Nat) :
    ∀ i : Int, evol v t (i+p)=evol v t i := by
  induction t with
  | zero => exact base
  | succ t ih =>
    intro i
    simp only [evol,show i+p-1=i-1+p by omega,show i+p+1=i+1+p by omega,ih]

/-- Equality of the two adjacent seam columns through a time interval lets
a finite strip close spatially while preserving its full trace on that interval. -/
theorem glue (x : Nat → Nat → Bool) (k p : Nat) (pos : 0 < p)
    (law : ∀ t < k, ∀ j, x (t+1) (j+1)=rule (x t j) (x t (j+1)) (x t (j+2)))
    (join : ∀ t ≤ k, ∀ j ≤ 1, x t (j+p)=x t j) :
    ∃ v : Int → Bool, (∀ i : Int, v (i+p)=v i) ∧
      ∀ t ≤ k, ∀ q ≤ p, evol v t q=x t q := by
  let v (i : Int) := x 0 (i%(p:Int)).toNat
  have periodic (i : Int) : v (i+p)=v i := by simp [v]
  refine ⟨v,periodic,?_⟩
  intro t
  induction t with
  | zero =>
    intro _ q hq
    by_cases lt : q<p
    · change x 0 (((q:Int) % p).toNat)=x 0 q
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      simp
    · have eq : q=p := by omega
      subst q
      simpa [evol,v] using (join 0 (by omega) 0 (by omega)).symm
  | succ t ih =>
    intro ht
    have prev := ih (by omega)
    have ext (z : Nat) (hz : z≤p+1) : evol v t z=x t z := by
      by_cases inside : z≤p
      · exact prev z inside
      · have eq : z=1+p := by omega
        subst z
        have wrap:=propagate v p periodic t 1
        simpa only [Nat.cast_add,Nat.cast_one,wrap,join t (by omega) 1 (by omega)] using prev 1 (by omega)
    have inner (j : Nat) (hj : j+1≤p) : evol v (t+1) (j+1:Nat)=x (t+1) (j+1) := by
      calc
        evol v (t+1) (j+1:Nat) = rule (evol v t j) (evol v t (j+1:Nat)) (evol v t (j+2:Nat)) := by
          simp only [evol,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Int.add_sub_cancel]
          congr 2
        _ = x (t+1) (j+1) := by rw [ext j (by omega),ext (j+1) (by omega),ext (j+2) (by omega),law t (by omega)]
    intro q hq
    cases q with
    | zero =>
      have cap : p-1+1=p := by omega
      have at_end : evol v (t+1) (p:Int)=x (t+1) p := by
        simpa only [cap] using inner (p-1) (by omega)
      have first : x (t+1) p=x (t+1) 0 := by simpa using join (t+1) ht 0 (by omega)
      have wrap : evol v (t+1) (p:Int)=evol v (t+1) 0 := by
        simpa using propagate v p periodic (t+1) 0
      exact wrap.symm.trans (at_end.trans first)
    | succ j => exact inner j hq

end Rule30Submission.RingGlue
