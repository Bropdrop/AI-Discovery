import Strip

namespace Rule30Submission.StripWeighted
open Polynomial Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.TileBoundary
open Rule30Submission.Strip
open scoped BigOperators

noncomputable def w (n s : Nat) : F := (fib n).coeff s

noncomputable def prior (n : Nat) : Nat→F
  | 0 => 0
  | s+1 => w n s

private theorem recurrence (n : Nat) : fib (n+2)=(1+X)*fib (n+1)+fib n := by
  cases n <;> simp [fib,NestCoeff.kernel]

theorem adjoint (n s : Nat) : w n s+w (n+1) s+w (n+2) s=prior (n+1) s := by
  cases s <;> simp only [w,recurrence,prior,add_mul,one_mul,coeff_add,coeff_X_mul,coeff_X_mul_zero]
  all_goals ring_nf
  all_goals simp only [show (2:F)=0 by decide,mul_zero,add_zero,zero_add]

noncomputable def tileRead (g : Site→State) (r n s : Nat) : F := dot (state (n,s)) (tile g r (n,s))

/-- This flux crosses the interface of coarse columns n and n+1. Its tile
    lane is measured on the west side. The two other terms are scalar cells. -/
noncomputable def side (g : Site→State) (r : Nat) (u : Nat→Nat→F) (n s : Nat) :=
  w (n+1) s*((tile g r (n,s)).2 + u n s) + w n s*u (n+1) s

noncomputable def cap (u : Nat→Nat→F) (n s : Nat) := prior n s*u n s

/-- A tile's original weighted readout is exactly the sum of its four fluxes.
    All coefficients come from the actual Sieve state. -/
theorem one (A : Nat) (east : Bool) (b : Int) (r n s : Nat) :
    let g := genuine A east b
    let u := sample A east b r
    tileRead g r (n+1) s =
      side g r u n s + side g r u (n+1) s + cap u (n+1) s + cap u (n+1) (s+1) := by
  dsimp only
  let g := genuine A east b
  let u := sample A east b r
  have h := face_eq A east b r n s
  change (tile g r (n,s)).2+(tile g r (n+1,s)).1 = u n s + u (n+1) s + u (n+1) (s+1) + u (n+2) s at h
  have h' := congrArg (fun x : F => (tile g r (n,s)).2+x) h
  simp only [←add_assoc,CharTwo.add_self_eq_zero,zero_add] at h'
  change w (n+1) s*(tile g r (n+1,s)).1+w (n+2) s*(tile g r (n+1,s)).2=_
  change _ = side g r u n s+side g r u (n+1) s+cap u (n+1) s+cap u (n+1) (s+1)
  rw [h']
  simp only [side,cap,show prior (n+1) (s+1)=w (n+1) s by rfl,←adjoint n s,show n+1+1=n+2 by omega]
  ring_nf
  all_goals simp only [show (2:F)=0 by decide,mul_zero,add_zero]

private theorem chain (h : Nat→F) (a K : Nat) :
    (∑ j ∈ Finset.range K, (h (a+j)+h (a+j+1)))=h a+h (a+K) := by
  induction K with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,show a+(k+1)=a+k+1 by omega]
    ring_nf
    simp only [show (2:F)=0 by decide,mul_zero,add_zero]

/-- Arbitrary rectangular array with its original pulse weights: size W*H
    in tiles, with all interior tile and cell values eliminated. -/
theorem rectangle (A : Nat) (east : Bool) (b : Int) (r W H N S : Nat) :
    let g := genuine A east b
    let u := sample A east b r
    (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range W, tileRead g r (N+j+1) (S+i)) =
      (∑ i ∈ Finset.range H, (side g r u N (S+i) + side g r u (N+W) (S+i))) +
      ∑ j ∈ Finset.range W, (cap u (N+j+1) S + cap u (N+j+1) (S+H)) := by
  dsimp only
  let g := genuine A east b
  let u := sample A east b r
  have row (s : Nat) :
      (∑ j ∈ Finset.range W, tileRead g r (N+j+1) s) =
        (side g r u N s + side g r u (N+W) s) +
          ∑ j ∈ Finset.range W, (cap u (N+j+1) s+cap u (N+j+1) (s+1)) := by
    have h (n : Nat) := one A east b r n s
    calc
      _ = ∑ j ∈ Finset.range W,
        ((side g r u (N+j) s+side g r u (N+j+1) s) +
        (cap u (N+j+1) s+cap u (N+j+1) (s+1))) := by
          apply Finset.sum_congr rfl
          intro j _; rw [←add_assoc]; exact h _
      _ = _ := by
        rw [Finset.sum_add_distrib, show (∑ j ∈ Finset.range W,
            (side g r u (N+j) s+side g r u (N+j+1) s)) = _ from chain (fun n => side g r u n s) N W]
  change (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range W, tileRead g r (N+j+1) (S+i))=_
  simp only [row,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (s:=Finset.range H) (t:=Finset.range W)]
  rw [Finset.sum_comm (s:=Finset.range H) (t:=Finset.range W)]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.sum_add_distrib]
  exact chain (cap u (N+j+1)) S H

end Rule30Submission.StripWeighted
