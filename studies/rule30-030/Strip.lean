import TileCore

namespace Rule30Submission.Strip
open Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.TileBoundary
open scoped BigOperators

def face (g : Site→State) (r n s : Nat) :=
  (tile g r (n,s)).2+(tile g r (n+1,s)).1

def patch (g : Site→State) (r K H n₀ S : Nat) : F :=
  ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range K, face g r (n₀+2*j) (S+i)

def sample (A : Nat) (east : Bool) (b : Int) (r n s : Nat) :=
  grid A east b (2^r*s) ((2^r:Nat)*(n:Int))

theorem face_eq (A : Nat) (east : Bool) (b : Int) (r n s : Nat) :
    let u := sample A east b r
    face (genuine A east b) r n s = u n s+u (n+1) s+u (n+1) (s+1)+u (n+2) s := by
  dsimp only
  rw [face,actual_neighbors]
  simp only [sample,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_add,mul_one]
  congr 2
  ring

def oddSites (u : Nat→Nat→F) (K n₀ s : Nat) :=
  ∑ j ∈ Finset.range K, u (n₀+2*j+1) s

private theorem cross (u : Nat→Nat→F) (K n₀ s : Nat) :
    (∑ j ∈ Finset.range K,
      (u (n₀+2*j) s+u (n₀+2*j+1) s+u (n₀+2*j+1) (s+1)+u (n₀+2*j+2) s)) =
    oddSites u K n₀ s + oddSites u K n₀ (s+1) + u n₀ s + u (n₀+2*K) s := by
  induction K with
  | zero => simp [oddSites,CharTwo.add_self_eq_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [oddSites,Finset.sum_range_succ,show n₀+2*(K+1)=n₀+2*K+2 by omega]
    ring_nf
    simp only [show (2:F)=0 by decide,mul_zero,add_zero]

/-- Telescoping over all fine bonds in the selected facing lanes leaves the
    bottom and top odd-site snapshots and just two exterior column histories. -/
theorem rectangle (A : Nat) (east : Bool) (b : Int) (r K H n₀ S : Nat) :
    let u := sample A east b r
    patch (genuine A east b) r K H n₀ S =
      oddSites u K n₀ S + oddSites u K n₀ (S+H) +
      ∑ i ∈ Finset.range H, (u n₀ (S+i) + u (n₀+2*K) (S+i)) := by
  dsimp only
  simp only [patch,face_eq,cross]
  induction H with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ H ih =>
    simp only [Finset.sum_range_succ,ih]
    rw [show S+(H+1)=S+H+1 by omega]
    ring_nf
    simp only [show (2:F)=0 by decide,mul_zero,add_zero]

/-- On a true singleton half-line, choose the remote endpoint beyond the
    support throughout the observation. The entire time boundary then consists
    of the stationary center alone. -/
theorem half_line (A : Nat) (r K H S : Nat)
    (far : A+2^r*(S+H)<2^r*(2*K)) :
    let u := sample A false 0 r
    patch (genuine A false 0) r K H 0 S =
      oddSites u K 0 S + oddSites u K 0 (S+H) +
      ∑ i ∈ Finset.range H, Rule30Submission.MovingEval.bit
        (Ruliology.CellularAutomata.Rule30Jen.cell (A+2^r*(S+i)) 0) := by
  rw [rectangle]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h : S+i≤S+H := by have := Finset.mem_range.mp hi; omega
  have b := Nat.mul_le_mul_left (2^r) h
  simp only [sample,grid,pos,Bool.false_eq_true,ite_false,Nat.cast_zero,mul_zero,zero_add]
  rw [Ruliology.CellularAutomata.Rule30Diagonals.cell_eq_false_of_gt _ (((2^r:Nat):Int)*((2*K:Nat):Int))
    (by exact_mod_cast (by omega : A+2^r*(S+i)<2^r*(2*K)))]
  simp [MovingEval.bit]

end Rule30Submission.Strip
