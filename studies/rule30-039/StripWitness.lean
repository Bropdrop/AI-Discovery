import StripClock
import GraphCriterion

namespace Rule30Submission.StripWitness

private def state (w : List Bool) (pos : 0<w.length) (phase : Nat) (rows : List Nat)
    (i : Nat) : StripClock.State 5 w :=
  (⟨(phase+i)%w.length,Nat.mod_lt _ pos⟩,
    fun j=>(rows.getD (i%rows.length) 0).testBit j.val)

/-- The witness retains the actual left and right exterior bits for each edge. -/
private def Tick {w : List Bool} (q : Nat→StripClock.State 5 w) (l r i : Nat) : Prop :=
  (q (i+1)).1.val=((q i).1.val+1)%w.length ∧
  (q i).2 ⟨1,by decide⟩=w[(q i).1.val] ∧
  (q (i+1)).2=Strip.next (q i).2 (l.testBit i) (r.testBit i)

private instance instTick {w : List Bool} (q : Nat→StripClock.State 5 w) (l r i : Nat) :
    Decidable (Tick q l r i) := by unfold Tick; infer_instance

private theorem cycle {w : List Bool} (n l r : Nat) (q : Nat→StripClock.State 5 w)
    (back : q n=q 0) (steps : ∀ i : Fin n,Tick q l r i.val) :
    GraphLock.Loop (StripClock.edge 5 w) (q 0) n q := by
  refine ⟨rfl,back,fun i hi=>?_⟩
  obtain ⟨phase,clock,eq⟩:=steps ⟨i,hi⟩
  exact ⟨phase,clock,l.testBit i,r.testBit i,eq⟩

private def path10a := state [true,false] (by decide) 0 [127, 129, 195, 100, 191, 129, 195, 100, 191, 129, 195, 100, 63, 65, 227, 52, 87, 209, 91, 201]
private theorem path10a_loop : GraphLock.Loop (StripClock.edge 5 [true,false]) (path10a 0) 20 path10a :=
  cycle 20 52428 2048 path10a (by decide +kernel) (by decide +kernel)

private def path10b := state [true,false] (by decide) 0 [127, 1, 3, 4, 15, 17, 59, 73, 127, 129, 195, 100, 63, 65, 227, 52, 87, 209, 91, 201]
private theorem path10b_loop : GraphLock.Loop (StripClock.edge 5 [true,false]) (path10b 0) 20 path10b :=
  cycle 20 52236 2177 path10b (by decide +kernel) (by decide +kernel)

/-- At one western and six eastern cells the clock 10 admits two competing returns. -/
theorem branching_10 : ¬GraphLock.Lock (StripClock.edge 5 [true,false]) (StripClock.label 5 [true,false]) := by
  intro locks
  have other : path10b 0=path10a 0 := by decide +kernel
  have equal := (GraphLock.necessary _ _ locks) _ 20 path10a path10b path10a_loop (other ▸ path10b_loop) 7 (by decide)
  exact (by decide +kernel : StripClock.label 5 _ (path10a 7) ≠ StripClock.label 5 _ (path10b 7)) equal

private def path100a := state [true,false,false] (by decide) 0 [7, 8, 156, 231, 56, 76, 119, 144, 249, 15, 16, 57, 79, 240, 25, 47, 96, 49, 91, 200, 124]
private theorem path100a_loop : GraphLock.Loop (StripClock.edge 5 [true,false,false]) (path100a 0) 21 path100a :=
  cycle 21 1423085 1114146 path100a (by decide +kernel) (by decide +kernel)

private def path100b := state [true,false,false] (by decide) 0 [7, 136, 220, 71, 232, 44, 103, 56, 76, 247, 16, 57, 79, 240, 25, 47, 96, 49, 91, 200, 124]
private theorem path100b_loop : GraphLock.Loop (StripClock.edge 5 [true,false,false]) (path100b 0) 21 path100b :=
  cycle 21 1423213 1114177 path100b (by decide +kernel) (by decide +kernel)

/-- At one western and six eastern cells the clock 100 admits two competing returns. -/
theorem branching_100 : ¬GraphLock.Lock (StripClock.edge 5 [true,false,false]) (StripClock.label 5 [true,false,false]) := by
  intro locks
  have other : path100b 0=path100a 0 := by decide +kernel
  have equal := (GraphLock.necessary _ _ locks) _ 21 path100a path100b path100a_loop (other ▸ path100b_loop) 8 (by decide)
  exact (by decide +kernel : StripClock.label 5 _ (path100a 8) ≠ StripClock.label 5 _ (path100b 8)) equal

private def path1100a := state [true,true,false,false] (by decide) 0 [126, 131, 197, 108, 166, 187, 136, 220, 70, 235, 40, 108, 38, 123, 8, 156, 230, 59, 72, 124, 134, 203, 120, 12, 150, 243, 29, 36]
private theorem path1100a_loop : GraphLock.Loop (StripClock.edge 5 [true,true,false,false]) (path1100a 0) 28 path1100a :=
  cycle 28 69345828 12871680 path1100a (by decide +kernel) (by decide +kernel)

private def path1100b := state [true,true,false,false] (by decide) 0 [126, 3, 5, 12, 150, 243, 29, 36, 126, 131, 197, 108, 38, 123, 8, 156, 230, 59, 72, 124, 134, 203, 120, 12, 150, 243, 29, 36]
private theorem path1100b_loop : GraphLock.Loop (StripClock.edge 5 [true,true,false,false]) (path1100b 0) 28 path1100b :=
  cycle 28 69346372 12871689 path1100b (by decide +kernel) (by decide +kernel)

/-- At one western and six eastern cells the clock 1100 admits two competing returns. -/
theorem branching_1100 : ¬GraphLock.Lock (StripClock.edge 5 [true,true,false,false]) (StripClock.label 5 [true,true,false,false]) := by
  intro locks
  have other : path1100b 0=path1100a 0 := by decide +kernel
  have equal := (GraphLock.necessary _ _ locks) _ 28 path1100a path1100b path1100a_loop (other ▸ path1100b_loop) 6 (by decide)
  exact (by decide +kernel : StripClock.label 5 _ (path1100a 6) ≠ StripClock.label 5 _ (path1100b 6)) equal

end Rule30Submission.StripWitness
