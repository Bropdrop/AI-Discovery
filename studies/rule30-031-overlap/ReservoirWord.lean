import R031

namespace Rule30Submission.ReservoirWord

/-- A spatial period of the prefix of length n. No continuation is assumed. -/
def Fits (f : Nat→Bool) (n p : Nat) := ∀ i,i+p<n → f (i+p)=f i

/-- Two locally periodic words are determined on their common interval by
    the first p+q positions. The argument works even close to the right edge. -/
theorem unique (f g : Nat→Bool) (n p q : Nat) (hp : 0<p) (hq : 0<q)
    (fp : Fits f n p) (gq : Fits g n q) (same : ∀ i,i<p+q → f i=g i) :
    ∀ i,i<n → f i=g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro room
    by_cases early : i<p+q
    · exact same _ early
    let j:=i-(p+q)
    have idx : j+p+q=i := by dsimp [j]; omega
    have ftop : f i=f (j+q) := by
      rw [←show j+q+p=i by omega]; exact fp _ (by omega)
    have gtop : g i=g (j+p) := by rw [←idx]; exact gq _ (by omega)
    calc
      f i = f (j+q) := ftop
      _ = g (j+q) := ih (j+q) (by omega) (by omega)
      _ = g j := gq j (by omega)
      _ = f j := (ih j (by omega) (by omega)).symm
      _ = f (j+p) := (fp j (by omega)).symm
      _ = g (j+p) := ih (j+p) (by omega) (by omega)
      _ = g i := gtop.symm

end Rule30Submission.ReservoirWord
