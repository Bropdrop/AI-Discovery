import GapMorse

namespace Rule30Submission.SampleSchedule
open Rule30Submission.GapMorse

/-- Sample slots of kicks in one five-gap tile, beginning with a kick. -/
def tile (b : Bool) (r : Nat) : Bool :=
  decide (r=0 ∨ r=8 ∨ r=13 ∨ r=18) || (!b && (r==3)) || (b && (r==5))

def gate (t : Nat) := tile (tm (t/23)) (t%23)

private def offset (b : Bool) (r : Nat) : Nat :=
  if r=0 then 0 else if r=1 then (if b then 5 else 3) else
  if r=2 then 8 else if r=3 then 13 else 18

def kickTime (i : Nat) := 23*(i/5) + offset (tm (i/5)) (i%5)

private theorem offset_lt (b : Bool) (r : Nat) : offset b r < 23 := by
  simp only [offset]; split_ifs <;> decide

private theorem tileAt (n r : Nat) (hr : r<23) : gate (23*n+r) = tile (tm n) r := by
  simp only [gate,show (23*n+r)/23=n by omega,show (23*n+r)%23=r by omega]

/-- The ordered differences between consecutive kick times are exactly the
buffered 3/5 gap sequence, including across tile boundaries. -/
theorem kick_clock (i : Nat) : kickTime (i+1)=kickTime i+gap i := by
  have rem : i%5<5 := by omega
  have inner : ∀ b : Bool, ∀ r : Fin 4, offset b (r.val+1) =
      offset b r.val + (if r.val=b.toNat then 3 else 5) := by decide +kernel
  by_cases last : i%5=4
  · have end5 : (4:Nat)≠(tm (i/5)).toNat := by cases tm (i/5) <;> decide
    simp only [kickTime,gap,last,show (i+1)%5=0 by omega,show (i+1)/5=i/5+1 by omega]
    simp [offset,end5,Nat.mul_add,Nat.add_assoc]
  · simp only [kickTime,gap,show (i+1)%5=i%5+1 by omega,show (i+1)/5=i/5 by omega]
    rw [inner _ ⟨i%5,by omega⟩,Nat.add_assoc]

theorem kicks_exactly (t : Nat) : gate t=true ↔ ∃ i, t=kickTime i := by
  constructor
  · intro h
    have table : ∀ (b : Bool) (r : Fin 23), tile b r=true →
      ∃ j : Fin 5, r.val=offset b j := by decide +kernel
    obtain ⟨j,hj⟩ := table (tm (t/23)) ⟨t%23,by omega⟩ h
    refine ⟨5*(t/23)+j.val,?_⟩
    simp only [kickTime,show (5*(t/23)+j.val)/5=t/23 by omega,
      show (5*(t/23)+j.val)%5=j.val by omega]
    change t%23=offset (tm (t/23)) j.val at hj
    omega
  · rintro ⟨i,rfl⟩
    unfold kickTime
    rw [tileAt _ _ (offset_lt _ _)]
    exact (by decide +kernel : ∀ (b : Bool) (j : Fin 5),tile b (offset b j)=true) _ ⟨i%5,by omega⟩

private def possible (r : Nat) := tile false r || tile true r

private theorem residue_possible (t : Nat) (ht : gate t=true) : possible (t%23)=true := by
  unfold possible
  change tile (tm (t/23)) (t%23)=true at ht
  cases h : tm (t/23) <;> rw [h] at ht <;> simp [ht]

private theorem stable : ∀ d : Fin 23, (∀ r : Fin 23, possible r = true →
    possible ((r.val+d.val)%23)=true) → d.val=0 := by decide +kernel

private theorem bitAt (n : Nat) : gate (23*n+5) = tm n := by
  rw [tileAt _ _ (by decide)]
  cases tm n <;> rfl

/-- No sample window has span greater than or equal to twice its period
plus 90. This is stronger than a uniform bound on span minus start minus
twice the period. The clock is synthetic and its eastern realizability is unknown. -/
theorem limited (s ℓ p : Nat) (hp : 0<p)
    (per : ∀ t, s≤t → t+p≤s+ℓ → gate (t+p)=gate t) : ℓ < 2*p+90 := by
  apply Nat.lt_of_not_ge
  intro long
  let j := (s+45)/46
  have align : s≤46*j ∧ 46*j≤s+45 := by dsimp [j]; omega
  have invariant : ∀ r : Fin 23, possible r = true → possible ((r.val+p)%23) = true := by
    intro r hr
    have disj : tile (tm j) r = true ∨ tile (!(tm j)) r=true := by
      unfold possible at hr
      cases tm j with
      | false => simpa using hr
      | true => simpa [or_comm] using hr
    obtain first | second := disj
    · have hit : gate (46*j+r.val) = true := by
        rw [show 46*j+r.val=23*(2*j)+r.val by omega,tileAt _ _ r.isLt,tm_even,first]
      have moved := (per (46*j+r.val) (by omega) (by omega)).trans hit
      simpa only [show (46*j+r.val+p)%23=(r.val+p)%23 by omega] using residue_possible _ moved
    · have hit : gate (46*j+23+r.val)=true := by
        rw [show 46*j+23+r.val=23*(2*j+1)+r.val by omega,tileAt _ _ r.isLt,tm_odd,second]
      have moved := (per (46*j+23+r.val) (by omega) (by omega)).trans hit
      simpa only [show (46*j+23+r.val+p)%23=(r.val+p)%23 by omega] using residue_possible _ moved
  have mod0 := stable ⟨p%23, by omega⟩ (fun r h => by
    simpa only [show (r.val+p%23)%23=(r.val+p)%23 by omega] using invariant r h)
  change p%23=0 at mod0
  apply no_overlap (p/23) (by omega) (2*j)
  intro i hi
  rw [←bitAt,←bitAt,show 23*(2*j+p/23+i)+5=23*(2*j+i)+5+p by omega]
  exact (per _ (by omega) (by omega)).symm

theorem nonperiodic : ¬∃ s p : Nat, 0<p ∧ ∀ t, s≤t → gate (t+p)=gate t := by
  rintro ⟨s,p,hp,per⟩
  have bound := limited s (2*p+90) p hp (fun t ht _ => per t ht)
  omega

end Rule30Submission.SampleSchedule
