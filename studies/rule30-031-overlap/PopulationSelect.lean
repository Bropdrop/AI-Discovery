import R031

namespace Rule30Submission.PopulationSelect

/-- At least n positive sites through K are occupied. -/
def Rich (row : Nat→Bool) (K n : Nat) :=
  ∃ S : Finset Nat,n≤S.card ∧ ∀ j∈S,0<j ∧ j≤K ∧ row j=true

theorem extend (row : Nat→Bool) (K K' n z : Nat) (old : Rich row K n)
    (lo : K<z) (hi : z≤K') (on : row z=true) : Rich row K' (n+1) := by
  obtain ⟨S,card,sites⟩ := old
  have fresh : z∉S := fun h => (Nat.not_le_of_lt lo) (sites z h).2.1
  refine ⟨insert z S,by rw [Finset.card_insert_of_notMem fresh]; omega,?_⟩
  intro j mem
  rcases Finset.mem_insert.mp mem with rfl|inS
  · exact ⟨by omega,hi,on⟩
  · obtain ⟨pos,cap,black⟩:=sites j inS
    exact ⟨pos,by omega,black⟩

/-- If every one of n consecutive disjoint blocks has an occupant, their
    occupants form a set of n different positive sites. -/
theorem split (row : Nat→Bool) (K W n : Nat) :
    Rich row (K+n*W) n ∨
    ∃ b : Fin n, ∀ x,K+b.val*W<x → x≤K+(b.val+1)*W → row x=false := by
  induction n with
  | zero => exact Or.inl ⟨∅,by simp,by simp⟩
  | succ n ih =>
    rcases ih with rich|⟨j,empty_⟩
    · by_cases late : ∃ z,K+n*W<z ∧ z≤K+(n+1)*W ∧ row z=true
      · obtain ⟨z,lo,hi,black⟩ := late
        exact Or.inl (extend _ _ _ _ _ rich lo hi black)
      · right
        refine ⟨⟨n,by omega⟩,?_⟩
        intro x lo hi
        cases hx : row x with
        | false => rfl
        | true => exact (late ⟨x,lo,hi,hx⟩).elim
    · exact Or.inr ⟨⟨j.val,by omega⟩,empty_⟩

/-- The last occupied site through L anchors a white segment of the
    original length, even if L itself is white. -/
theorem anchor (row : Nat→Bool) (K L W : Nat) (before : K≤L)
    (hit : ∃p,0<p ∧ p≤K ∧ row p=true)
    (white : ∀x,L<x → x≤L+W → row x=false) :
    ∃j,j≤L ∧ row j=true ∧ ∀x,j<x → x≤j+W → row x=false := by
  let S:=(Finset.range (L+1)).filter (fun x => row x=true)
  have mem (j : Nat) : j∈S ↔ j≤L ∧ row j=true := by simp [S]
  obtain ⟨p,_,cap,black⟩:=hit
  have non : S.Nonempty:=⟨p,(mem p).mpr ⟨by omega,black⟩⟩
  let j:=S.max' non
  obtain ⟨bound,on⟩ := (mem j).mp (Finset.max'_mem _ _)
  refine ⟨j,bound,on,?_⟩
  intro x lo hi
  by_cases early : x≤L
  · cases hx : row x with
    | false => rfl
    | true =>
      have top : x≤j := Finset.le_max' S x ((mem x).mpr ⟨early,hx⟩)
      omega
  · exact white x (by omega) (by omega)

end Rule30Submission.PopulationSelect
