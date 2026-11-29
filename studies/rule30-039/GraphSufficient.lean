import GraphBase
import Mathlib.Data.Set.Finite.Basic

namespace Rule30Submission.GraphLock

private def join {V : Type} (n : Nat) (q r : Nat → V) (i : Nat) : V :=
  if i < n then q i else r (i-n)

private theorem join_loop {V : Type} {edge : V → V → Prop} {x : V} {n m : Nat}
    {q r : Nat → V} (a : Loop edge x n q) (b : Loop edge x m r) :
    Loop edge x (n+m) (join n q r) := by
  refine ⟨?_,?_,?_⟩
  · by_cases h : 0<n
    · simpa [join, h] using a.1
    · simpa [join, h] using b.1
  · simpa [join,show ¬ n+m<n by omega] using b.2.1
  · intro i hi
    by_cases h : i+1<n
    · simpa [join,h,show i<n by omega] using a.2.2 i (by omega)
    · by_cases l : i<n
      · have boundary : i+1=n := by omega
        have e := a.2.2 i l
        rw [boundary, a.2.1] at e
        simpa [join, l, h, boundary, b.1] using e
      · have e := b.2.2 (i-n) (by omega)
        simpa [join,l,h,show i+1-n=i-n+1 by omega] using e

/-- At an infinitely revisited vertex, equal-length agreement at that vertex
alone forces every positive return length to be a period from the visit onward. -/
theorem return_period {V : Type} (edge : V → V → Prop) (label : V → Bool)
    (q : Nat → V) (path : ∀ i,edge (q i) (q (i+1))) (a P : Nat) (positive : 0<P)
    (loopback : q (a+P)=q a) (returns : ∀ N,∃ b,N≤b ∧ q b=q a)
    (agree : ∀ n (v w : Nat → V), Loop edge (q a) n v → Loop edge (q a) n w →
        ∀ i,i<n → label (v i)=label (w i)) :
    ∀ t,a≤t → label (q (t+P))=label (q t) := by
  intro t ht
  obtain ⟨b,late,back⟩ := returns (t+P+1)
  let u (i : Nat) := q (a+i)
  have hpath (i : Nat) : edge (u i) (u (i+1)) := by simpa [u,Nat.add_assoc] using path (a+i)
  have hP : Loop edge (q a) P u := ⟨by simp [u],loopback,fun i _=>hpath i⟩
  have hB : Loop edge (q a) (b-a) u := ⟨by simp [u],by simpa [u,show a+(b-a)=b by omega] using back,fun i _=>hpath i⟩
  have eq := agree (P+(b-a)) _ _ (join_loop hP hB)
    (show Loop edge (q a) (P+(b-a)) _ by rw [Nat.add_comm P]; exact join_loop hB hP)
    (t-a+P) (by omega)
  simpa only [join,ite_eq_right (show ¬ t-a+P<P by omega),ite_eq_left (show t-a+P<b-a by omega),
    Nat.add_sub_cancel,u,show a+(t-a)=t by omega,show a+(t-a+P)=t+P by omega] using eq.symm

/-- Finite vertex sets force some visited vertex to return arbitrarily late. -/
theorem recurrent_vertex {V : Type} [Fintype V] (q : Nat → V) :
    ∃ x,∀ N,∃ t,N≤t ∧ q t=x := by
  classical
  obtain ⟨x,large⟩ := Finite.exists_infinite_fiber q
  refine ⟨x,fun N=>?_⟩
  obtain ⟨t,hit,late⟩ := (Set.infinite_coe_iff.mp large).exists_notMem_finset (Finset.range N)
  exact ⟨t,by simpa using late,hit⟩

/-- Compare the commuting outputs AB and BA of two loops at a recurrent
vertex. A is fixed and B contains any prescribed length of the actual tail. -/
theorem sufficient {V : Type} [Fintype V] (edge : V → V → Prop) (label : V → Bool) :
    Agree edge label → Lock edge label := by
  intro agree q path
  obtain ⟨x,returns⟩:=recurrent_vertex q
  obtain ⟨a,_,atA⟩:=returns 0
  obtain ⟨b,later,atB⟩:=returns (a+1)
  have more (N : Nat) : ∃ t,N≤t ∧ q t=q a := by simpa only [atA] using returns N
  exact ⟨a,b-a,by omega,return_period edge label q path a (b-a) (by omega)
    (by simpa only [show a+(b-a)=b by omega,atA] using atB) more (agree (q a))⟩

end Rule30Submission.GraphLock
