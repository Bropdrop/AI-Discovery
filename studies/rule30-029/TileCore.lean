import TileBoundary

namespace Rule30Submission.TileCore
open Rule30Submission.SourceMemory Rule30Submission.MovingEval Rule30Submission.Sieve
open Rule30Submission.TileTransfer Rule30Submission.TileBoundary

def within (p : Nat) (i j : Site) :=
  p*i.1≤j.1 ∧ j.1<p*i.1+p ∧ p*i.2≤j.2 ∧ j.2<p*i.2+p

private theorem subset (digit : Digit) (p : Nat) (i j : Site)
    (h : within p (child digit i) j) : within (p*2) i j := by
  obtain ⟨n,s⟩ := i
  cases digit <;> simp only [within,child,Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at * <;> omega

theorem local_tile (g h : Site→State) (r : Nat) (i : Site)
    (agree : ∀ j, within (2^r) i j → g j=h j) : tile g r i=tile h r i := by
  induction r generalizing i with
  | zero => exact agree i (by simp [within])
  | succ r ih =>
    have e (z : Digit) := ih (child z i) (fun j hj=>agree j (by
      rw [Nat.pow_succ]; exact subset z _ _ _ hj))
    rw [tile,tile,e,e,e,e]

def masked (A : Nat) (east : Bool) (b : Int) (i : Site) : State :=
  if |pos east b i.1|≤(i.2:Int) then genuine A east b i else 0

/-- For a square inside the restarted forward cone the four-column identity
    still applies to the actual masked source. Checking the two bottom corners
    suffices for every cell of the square, in either orientation. -/
theorem actual_interior (A : Nat) (east : Bool) (b : Int) (r n s : Nat)
    (first : |pos east b (2^r*n:Nat)|≤(2^r*s:Nat))
    (last : |pos east b ((2^r*n:Nat)+((2^r:Nat):Int)-1)|≤(2^r*s:Nat)) :
    tile (masked A east b) r (n,s) =
      summary r (grid A east b) (2^r*s) ((2^r:Nat)*(n:Int)) := by
  rw [←actual A east b r (n,s)]
  apply local_tile
  rintro ⟨j,u⟩ h
  have h' := h
  change 2^r*n≤j ∧ j<2^r*n+2^r ∧ 2^r*s≤u ∧ u<2^r*s+2^r at h'
  change (if |pos east b (j:Int)|≤(u:Int) then _ else _) = _
  apply ite_eq_left
  cases east <;> simp only [pos,Bool.false_eq_true,ite_false,ite_true,abs_le] at * <;> omega

end Rule30Submission.TileCore
