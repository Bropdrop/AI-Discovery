import R035

namespace Rule30Submission.WesternAnchor
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.ResetTail

private def profile (t j : Nat) : Bool :=
  decide (j=0 ∨ j=1 ∨ j=4 ∨ t%2=1 ∧ (j=3 ∨ j=5 ∨ j=6))

private theorem clock (t : Nat) (old : 2≤t) : ∀ j<8,D j t=profile t j := by
  induction t,old using Nat.le_induction with
  | base =>
    intro j small
    interval_cases j <;> decide
  | succ t old ih =>
    intro j small
    rcases j with _|j
    · rw [D_zero]; rfl
    rcases j with _|j
    · rw [D_one]; rfl
    have nextD := D_step j t
    rw [ih j (by omega),ih (j+1) (by omega),ih (j+2) small] at nextD
    rw [nextD]
    have table : ∀ s : Fin 2, ∀ q : Fin 6,
        xor (profile s q) (profile s (q.val+1) || profile s (q.val+2))=
          profile (s.val+1) (q.val+2) := by decide
    have eq:=table ⟨t%2,by omega⟩ ⟨j,by omega⟩
    simpa only [profile,Nat.mod_mod,show (t%2+1)%2=(t+1)%2 by omega] using eq

/-- Every age from two onward has a genuine inverse reset within seven sites
of the western edge. The short and long markers alternate. -/
theorem each_age (t : Nat) (old : 2≤t) :
    (t%2=0 ∧ Reset (cell t) (3-(t:Int)) 1) ∨
    (t%2=1 ∧ Reset (cell t) (2-(t:Int)) 4) := by
  have val (j : Nat) (h : j<8) : cell t ((j:Int)-t)=profile t j := clock t old j h
  rcases (show t%2=0 ∨ t%2=1 by omega) with even|odd
  · refine Or.inl ⟨even,val 3 (by decide) |>.trans ?_,?_,?_⟩
    · simp [profile,even]
    · rw [show 3-(t:Int)+(1:Nat)+1=5-t by omega]; exact (val 5 (by decide)).trans (by simp [profile,even])
    · intro s hs
      rw [show 3-(t:Int)+(s:Int)+1=4-t by omega]; exact (val 4 (by decide)).trans (by rfl)
  · refine Or.inr ⟨odd,val 2 (by decide) |>.trans ?_,?_,?_⟩
    · simp [profile]
    · rw [show 2-(t:Int)+(4:Nat)+1=7-t by omega]; exact (val 7 (by decide)).trans (by simp [profile,odd])
    · intro s hs
      rw [show 2-(t:Int)+(s:Int)+1=((s+3:Nat):Int)-t by omega,val (s+3) (by omega)]
      interval_cases s <;> simp [profile,odd]

/-- A reset this near the edge cannot be followed by even one earlier
compatible reset anywhere in the singleton. This covers all allowed earlier
run lengths, not just 010. A longer corridor may end at this marker. -/
theorem terminal {t : Nat} {p : Int} {m : Nat}
    (shallow : p≤3-((t+1:Nat):Int)) (later : Reset (cell (t+1)) p (3*m+1)) :
    ¬∃ q : Int, ∃ n : Nat, q+(3*n+1:Nat)+1<p ∧ Reset (cell t) q (3*n+1) := by
  rintro ⟨q,n,before,_,end_,run⟩
  have on := black (cell t) p m later
  have offpos : q+(3*n+1:Nat)+1≤p-2 := by
    by_contra! near
    rw [show q+(3*n+1:Nat)+1=p-1 by omega,on] at end_
    contradiction
  have hit := run (3*n) (by omega)
  rw [cell_eq_false_of_lt _ _ (by omega)] at hit
  contradiction

end Rule30Submission.WesternAnchor
