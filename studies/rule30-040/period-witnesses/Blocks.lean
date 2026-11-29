import PhaseCover

namespace Rule30Submission.Blocks
open Ruliology.CellularAutomata Rule30Prize
open Rule30Submission.PhaseCover

/-- Each white sample in the first observed word belongs to a block starting
with 9j black samples, and has offset strictly less than 13j. -/
def Layout (T P : Nat) : Prop :=
  ∀ r<P, forecast T P r=false → ∃ b j : Nat, 0<j ∧ b≤r ∧ r<b+13*j ∧
    ∀ k<9*j, forecast T P (b+k)=true

theorem covered_at_launch (T P : Nat) (layout : Layout T P) : CoveredFrom T P 0 := by
  classical
  intro r hr hw
  simp only [Nat.zero_add] at hw ⊢
  obtain ⟨b,j,pos,initial,last,black⟩ := layout r hr hw
  let pale (i : Nat) : Prop := forecast T P (b+i)=false
  have existsWhite : ∃ i,pale i := ⟨r-b,by simpa only [pale,show b+(r-b)=r by omega] using hw⟩
  let v := Nat.find existsWhite
  have white : pale v := Nat.find_spec existsWhite
  have limit : v≤r-b := Nat.find_min' existsWhite (by simpa only [pale,show b+(r-b)=r by omega] using hw)
  have minimum : 9*j≤v := by
    by_contra h
    have dark := black v (by omega)
    change forecast T P (b+v)=false at white
    rw [dark] at white
    contradiction
  refine ⟨b+(v-9*j),j,r-(b+v),pos,by omega,?_,?_,Or.inl (by omega)⟩
  · intro k hk
    have prev := Nat.find_min existsWhite (show v-9*j+k<v by omega)
    change forecast T P (b+(v-9*j+k))≠false at prev
    simpa only [Nat.add_assoc] using Bool.eq_true_of_not_eq_false prev
  · simpa only [show b+(v-9*j)+9*j=b+v by omega] using white

/-- In particular, any concatenation of blocks `1^(9j) v`, with j positive
and v of length at most 4j, breaks its prescribed lag by this bound. -/
theorem block_hit (T P : Nat) (hp : 0<P) (layout : Layout T P) : Hit T (2*T+P) P := by
  simpa using covered_from_hit T P 0 hp (covered_at_launch T P layout)

/-- A forecast with no consecutive black cells and a white phase escapes the
black-run test, no matter how long the warmup. -/
theorem unshielded (T P H r : Nat) (hr : r<P) (pale : forecast T P (H+r)=false)
    (isolated : ∀ n, forecast T P n=true → forecast T P (n+1)=false) : ¬ CoveredFrom T P H := by
  intro cover
  obtain ⟨b,j,_,pos,_,black,_,_⟩ := cover r hr pale
  have a := black 0 (by omega)
  rw [Nat.add_zero] at a
  have z := isolated b a
  rw [black 1 (by omega)] at z
  contradiction

end Rule30Submission.Blocks
