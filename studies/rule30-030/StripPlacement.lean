import StripCore
import StripWeighted

namespace Rule30Submission.StripPlacement
open Rule30Submission.Sieve Rule30Submission.TileCore Rule30Submission.TileBoundary
open Rule30Submission.StripCore Rule30Submission.StripWeighted

/-- All scalar Sieve-weighted tiles on this side of the center, including
    both coefficient lanes of every one of the 2K coarse spatial columns. -/
noncomputable def slab (g : Site→State) (r D K H S : Nat) : F :=
  ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range (2*K), tileRead g r (D-2*K+j) (S+i)

theorem exact (east : Bool) (A r D K H S : Nat)
    (forward : 2*K≤S) (backward : S+H+2*K≤D) :
    let c := base east (2^r*D)
    slab (masked A east c) r D K H S = slab (genuine A east c) r D K H S := by
  dsimp only [slab]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have il := Finset.mem_range.mp hi
  unfold tileRead
  rw [same_tile east A r D K H S j (S+i) (Finset.mem_range.mp hj) (by omega) (by omega)
    forward backward]

/-- The full masked scalar sum of this slab equals its two side fluxes and two cap sums.
    This includes empty windows and either orientation. The side fluxes are
    evaluated on the genuine evolution. -/
theorem perimeter (east : Bool) (A r D K H S : Nat)
    (forward : 2*K≤S) (backward : S+H+2*K≤D) :
    let c := base east (2^r*D)
    let g := genuine A east c
    let u := Strip.sample A east c r
    let N := D-2*K-1
    slab (masked A east c) r D K H S =
      (∑ i ∈ Finset.range H, (side g r u N (S+i)+side g r u (N+2*K) (S+i))) +
      ∑ j ∈ Finset.range (2*K), (cap u (D-2*K+j) S+cap u (D-2*K+j) (S+H)) := by
  dsimp only
  rw [exact east A r D K H S forward backward]
  by_cases pos : 0<D-2*K
  · simpa only [slab,show ∀ j, D-2*K-1+j+1=D-2*K+j by intro j; omega] using
      StripWeighted.rectangle A east (base east (2^r*D)) r (2*K) H (D-2*K-1) S
  · have k : K=0 := by omega
    have h : H=0 := by omega
    simp [slab,k,h]

end Rule30Submission.StripPlacement
