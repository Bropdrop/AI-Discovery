import StripClock
import GraphCriterion

namespace Rule30Submission.StripLiftWitness
open StripClock GraphLock

private def state (e : Nat) (w : List Bool) (pos : 0<w.length) (phase : Nat)
    (rows : List Nat) (i : Nat) : State e w :=
  (⟨(phase+i)%w.length,Nat.mod_lt _ pos⟩,fun j=>(rows.getD (i%rows.length) 0).testBit j.val)

private def Tick {e : Nat} {w : List Bool} (q : Nat→State e w) (l r i : Nat) : Prop :=
  (q (i+1)).1.val=((q i).1.val+1)%w.length ∧
  (q i).2 ⟨1,by omega⟩=w[(q i).1.val] ∧
  (q (i+1)).2=Strip.next (q i).2 (l.testBit i) (r.testBit i)

private instance {e : Nat} {w : List Bool} (q : Nat→State e w) (l r i : Nat) :
    Decidable (Tick q l r i) := by unfold Tick; infer_instance

private theorem valid {e : Nat} {w : List Bool} (n l r : Nat) (q : Nat→State e w)
    (back : q n=q 0) (steps : ∀ i : Fin n,Tick q l r i.val) :
    Loop (edge e w) (q 0) n q := by
  refine ⟨rfl,back,fun i hi=>?_⟩
  obtain ⟨phase,clock,eq⟩:=steps ⟨i,hi⟩
  exact ⟨phase,clock,l.testBit i,r.testBit i,eq⟩

private theorem project {e f : Nat} (h : e≤f) {w : List Bool} {n : Nat} {x : State f w}
    (q : Nat→State f w) (cycle : Loop (edge f w) x n q) :
    Loop (edge e w) (trim h x) n (fun i=>trim h (q i)) :=
  ⟨congrArg (trim h) cycle.1,congrArg (trim h) cycle.2.1,fun j bound=>trim_edges h (cycle.2.2 j bound)⟩

private def alt := [true,false]
private def altA := state 8 alt (by decide) 1 [4, 15, 17, 1083, 1609, 1023, 1025, 1539, 772, 399, 721, 1627, 969, 127, 129, 451, 612, 959, 1153, 1987, 100, 191, 1409, 1219, 1892, 319, 961, 1123, 1716, 663, 1777, 539, 1833, 495, 545, 1907, 284, 935, 185, 1423, 1233, 1883, 329, 895, 257, 899, 196, 367, 801, 499, 540, 1831, 505, 527, 785, 1467, 1161, 2015, 65, 227, 308, 983, 1105, 1755, 585, 2047, 1, 3]
set_option maxRecDepth 8000 in
private theorem altA_loop : Loop (edge 8 alt) (altA 0) 68 altA :=
  valid 68 149305129353071919489 9333067015590148 altA (by decide +kernel) (by decide +kernel)

private def altB := state 8 alt (by decide) 1 [4, 1039, 1553, 827, 1481, 1151, 1665, 707, 1636, 959, 129, 451, 612, 1983, 129, 451, 612, 959, 1153, 1987, 100, 191, 1409, 1219, 1892, 319, 961, 1123, 1716, 663, 1777, 539, 1833, 495, 545, 1907, 284, 935, 185, 1423, 1233, 1883, 329, 895, 257, 899, 196, 367, 801, 499, 540, 1831, 505, 527, 785, 1467, 1161, 2015, 65, 227, 308, 983, 1105, 1755, 585, 2047, 1, 3]
set_option maxRecDepth 8000 in
private theorem altB_loop : Loop (edge 8 alt) (altB 0) 68 altB :=
  valid 68 149305129353071925633 9333067015586305 altB (by decide +kernel) (by decide +kernel)

private def cat := [false,false,false,false,false,false,true,true,false,true,true,true,true,true,true,true]
private def catA := state 5 cat (by decide) 0 [0, 0, 0, 0, 0, 129, 194, 103, 57, 78, 242, 30, 34, 118, 146, 255]
set_option maxRecDepth 8000 in
private theorem catA_loop : Loop (edge 5 cat) (catA 0) 16 catA :=
  valid 16 48944 144 catA (by decide +kernel) (by decide +kernel)

private def catB := state 5 cat (by decide) 0 [0, 128, 192, 96, 176, 153, 238, 35, 116, 150, 242, 30, 34, 118, 146, 255]
set_option maxRecDepth 8000 in
private theorem catB_loop : Loop (edge 5 cat) (catB 0) 16 catB :=
  valid 16 48816 1 catB (by decide +kernel) (by decide +kernel)

/-- The same two 68-tick alternating executions return at the same vertex and
disagree at tick 12, simultaneously at every eastern width one through nine. -/
theorem alternating_lifts :
    ∃ x : State 8 [true,false], ∃ q r : Nat→State 8 [true,false],
      ∀ e (h : e≤8), Loop (edge e [true,false]) (trim h x) 68 (fun t=>trim h (q t)) ∧
        Loop (edge e [true,false]) (trim h x) 68 (fun t=>trim h (r t)) ∧
        label e [true,false] (trim h (q 12))≠label e [true,false] (trim h (r 12)) := by
  refine ⟨altA 0,altA,altB,fun e h=>⟨project h _ altA_loop,?_,?_⟩⟩
  · have base : altB 0=altA 0 := by decide +kernel
    exact project h _ (base ▸ altB_loop)
  · intro same
    have old : label 8 alt (altA 12)≠label 8 alt (altB 12) := by decide +kernel
    exact old (((@trim_labels e 8 h alt (altA 12)).symm.trans same).trans (@trim_labels e 8 h alt (altB 12)))

theorem alternating_resists (e : Nat) (h : e≤8) :
    ¬Lock (edge e [true,false]) (label e [true,false]) := by
  obtain ⟨x,q,r,all_⟩:=alternating_lifts
  obtain ⟨a,b,neq⟩:=all_ e h
  exact fun locks=>neq ((necessary _ _ locks) _ 68 _ _ a b 12 (by decide))

/-- A pair of legal 16-tick strip loops refutes the naïve concatenation rule for
the two separately locking eight-letter clocks. Their masks split at tick 8. -/
theorem failed_composition :
    ¬Lock (edge 5 ([false,false,false,false,false,false,true,true]++[false,true,true,true,true,true,true,true]))
      (label 5 ([false,false,false,false,false,false,true,true]++[false,true,true,true,true,true,true,true])) := by
  intro locks
  have base : catB 0=catA 0 := by decide +kernel
  have same:= (necessary _ _ locks) _ 16 catA catB catA_loop (base ▸ catB_loop) 8 (by decide)
  exact (by decide +kernel : label 5 cat (catA 8)≠label 5 cat (catB 8)) same

end Rule30Submission.StripLiftWitness
