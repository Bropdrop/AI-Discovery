import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

namespace Rule30Submission.EasternSupport
open Ruliology.CellularAutomata Rule30PeriodTwoSideways Rule30ZeroBoundary

/-- A periodic window of eastern white-phase readings forces a black cell in
a specified finite interval of the single, unshifted reconstructed western row. -/
theorem localized_black (R : Nat → Bool) (s ℓ p : Nat) (positive : 0 < p)
    (periodic : ∀ i, s ≤ i → i+p ≤ s+ℓ → u R (i+p) = u R i) :
    ∃ k, 1 ≤ k ∧ k ≤ 2*(s+ℓ)+3 ∧ Psi R k = true ∧ 2*ℓ+4 ≤ 2*s+k+4*p := by
  let N := 2*(s+ℓ)+3
  let L := fun k => if k ≤ N then Psi R k else false
  have keep (i : Nat) (hi : i ≤ N) : L i = Psi R i := by simp [L,hi]
  have tail (i : Nat) (hi : N < i) : L i = false := by simp [L,Nat.not_le_of_gt hi]
  have first : L 1 = true := by
    rw [keep 1 (by dsimp [N]; omega)]
    exact Psi_inX R 0
  obtain ⟨k,hk,black,beyond⟩ := last_black first N tail
  have inRange : k ≤ N := by
    apply Nat.le_of_not_gt
    intro ht
    rw [tail k ht] at black
    contradiction
  have cone (t : Nat) (ht : t ≤ 2*(s+ℓ)+2) : zrow L t 1 = zrow (Psi R) t 1 := by
    exact zrow_light_cone _ _ (fun j _ hj => keep j (by dsimp [N]; omega))
  have oddAt (i : Nat) : zrow (Psi R) (2*i+1) 1 = !u R i := Psi_free R i
  have estimate := jen_clock hk black beyond (T := 2*s) (ℓ := 2*ℓ+2) (P := 2*p) (by omega)
    (fun t start finish => by
      rw [cone (t+2*p) (by omega), cone t (by omega)]
      by_cases even : t%2=0
      · rw [show t=2*(t/2) by omega,show 2*(t/2)+2*p=2*(t/2+p) by omega,
          Psi_inX,Psi_inX]
      · have eq := periodic (t/2) (by omega) (by omega)
        rw [show t=2*(t/2)+1 by omega,show 2*(t/2)+1+2*p=2*(t/2+p)+1 by omega,
          oddAt,oddAt,eq])
  exact ⟨k,hk,inRange,(keep k inRange).symm.trans black,by omega⟩

/-- If the eastern white-phase readings have a periodic tail, black cells in
the unshifted western row have bounded gaps, uniformly beyond any depth. -/
theorem black_in_every_interval (R : Nat → Bool) (s p : Nat) (positive : 0 < p)
    (periodic : ∀ i, s ≤ i → u R (i+p) = u R i) (D : Nat) :
    ∃ k, D ≤ k ∧ k ≤ D+4*s+4*p ∧ Psi R k = true := by
  let ℓ := (D+1)/2+s+2*p-2
  obtain ⟨k,_,hi,black,lo⟩ := localized_black R s ℓ p positive
    (fun i start _ => periodic i start)
  dsimp only [ℓ] at hi lo
  exact ⟨k,by omega,by omega,black⟩

end Rule30Submission.EasternSupport
