import StripClock

namespace Rule30Submission.StripDelay
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.StripClock

/-- For two finite strip trajectories driven in the same phase and starting
at exactly the same row, the free right exterior can first distinguish the
masked observer only after e+1 ticks (the number of eastern cells). -/
theorem common_prefix {e n : Nat} {w : List Bool} (q r : Nat→State e w)
    (start : q 0=r 0) (path : ∀ i<n,edge e w (q i) (q (i+1)))
    (path' : ∀ i<n,edge e w (r i) (r (i+1))) :
    ∀ i<n,i<e+1 → label e w (q i)=label e w (r i) := by
  have phase (i : Nat) (bound : i≤n) : (q i).1=(r i).1 := by
    induction i with
    | zero => rw [start]
    | succ i ih =>
      apply Fin.ext
      exact ((path i (by omega)).1.trans (by rw [ih (by omega)])).trans (path' i (by omega)).1.symm
  have center_ (i : Nat) (small : i<n) : (q i).2 ⟨1,by omega⟩=(r i).2 ⟨1,by omega⟩ := by
    exact ((path _ small).2.1.trans (congrArg (fun k : Fin w.length => w[k.val]) (phase i (by omega)))).trans (path' _ small).2.1.symm
  have cone (i : Nat) (small : i<n) (j : Fin (e+3)) (positive : 1≤j.val)
      (safe : j.val+i<e+3) : (q i).2 j=(r i).2 j := by
    induction i generalizing j with
    | zero => rw [start]
    | succ i ih =>
      by_cases isCenter : j.val=1
      · simpa only [show j=(⟨1,by omega⟩:Fin (e+3)) from Fin.ext isCenter] using center_ (i+1) small
      obtain ⟨l1,r1,h1⟩:=(path i (by omega)).2.2
      obtain ⟨l2,r2,h2⟩:=(path' i (by omega)).2.2
      rw [h1,h2]
      have l:¬j.val=0:=by omega
      have yes:j.val+1<e+3:=by omega
      unfold Strip.next Strip.west Strip.east
      rw [dite_eq_right l,dite_eq_right l,dite_eq_left yes,dite_eq_left yes]
      rw [ih (by omega) ⟨j.val-1,by omega⟩ (by dsimp;omega) (by dsimp;omega),
        ih (by omega) j positive (by omega),
        ih (by omega) ⟨j.val+1,yes⟩ (by dsimp;omega) (by dsimp;omega)]
  intro i small safe
  change ((q i).2 _ || (q i).2 _) = ((r i).2 _ || (r i).2 _)
  rw [center_ _ small,cone i small ⟨2,by omega⟩ (by dsimp;omega) (by dsimp;omega)]

/-- Every pair of equal-length conflicting output loops at a common state
has its first possible unequal coordinate at least the eastern width. -/
theorem mismatch_depth {e n i : Nat} {w : List Bool} (x : State e w)
    {q r : Nat→State e w} (left : GraphLock.Loop (edge e w) x n q)
    (right : GraphLock.Loop (edge e w) x n r) (index : i<n)
    (diff : label e w (q i)≠label e w (r i)) : e+1≤ i := by
  by_contra! tooSoon
  exact diff (common_prefix q r (left.1.trans right.1.symm) left.2.2 right.2.2 i index tooSoon)

end Rule30Submission.StripDelay
