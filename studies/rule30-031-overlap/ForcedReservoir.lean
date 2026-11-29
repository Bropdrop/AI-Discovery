import ReservoirReadings
import SixClock

namespace Rule30Submission.ForcedReservoir
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.SourceDecoder Rule30Submission.CentralFork Rule30Submission.OverlapOrbit
open Rule30Submission.ReservoirReadings

/-- Only a center word and a temporal *difference* of the central source
    are prescribed. The absolute source word and all neighboring cells are free. -/
def Observations (u : History) (T : Nat) : Prop :=
  (∀ s,u (T+s) 0=bit 845 s) ∧
  ∀ s,block u 0 (T+s+6)= !block u 0 (T+s)

private theorem toggle (s : Nat) : bit 378 (s+6)= !bit 378 s := by
  have q : ∀ j : Fin 12,bit 378 (j.val+6)= !bit 378 j.val := by decide +kernel
  have e:=q ⟨s%12,by omega⟩
  simpa only [bit,Nat.mod_add_mod,Nat.mod_mod] using e

/-- The bi-infinite periodic control actually realizes both observations. -/
theorem control : Observations field 0 := by
  refine ⟨fun s=>by simpa only [Nat.zero_add] using center_code s,?_⟩
  intro s
  simpa only [Nat.zero_add,block_code] using toggle s

/-- The two observational inputs allow precisely the two reference alignments
    supplied by six-step translation of the stationary block clock. -/
theorem match_phase (u : History) (law : Genuine u) (T : Nat) (obs : Observations u T) :
    ∃ A, (A=0 ∨ A=6) ∧ Match u T A := by
  rcases SixClock.word u law T obs.1 obs.2 with same|opposite
  · refine ⟨0,Or.inl rfl,?_⟩
    intro s
    rw [Nat.zero_add,center_code,block_code]
    exact ⟨obs.1 s,same s⟩
  · refine ⟨6,Or.inr rfl,?_⟩
    intro s
    rw [Nat.add_comm 6 s,center_six,center_code,block_code]
    exact ⟨obs.1 s,opposite s⟩

/-- Complete necessity for this six-phase mechanism. All western columns
    agree with the actual period-138 reference at all later times. At age
    T+2, every following 138 western depths contain a black cell. -/
theorem western (v : Int→Bool) (T : Nat) (obs : Observations (evol v) T) :
    ∃ A, (A=0 ∨ A=6) ∧
      (∀ s d : Nat,evol v (T+2+s) (-(d:Int))=field (A+2+s) (-(d:Int))) ∧
      ∀ B : Nat,∃ d : Nat,B<d ∧ d≤B+138 ∧ evol v (T+2) (-(d:Int))=true := by
  obtain ⟨A,phase,match_⟩:=match_phase _ (fun _ _=>rfl) T obs
  have cols:=columns v T A match_
  refine ⟨A,phase,?_,ReservoirWestern.western_black v _ _ cols⟩
  intro s d
  exact ReservoirWestern.west_at_age v _ _ (fun j=>by
    simpa only [Nat.add_assoc] using cols (s+j)) d

private theorem support (v : Int→Bool) (T : Nat) (lo : Int)
    (off : ∀ x<lo,evol v T x=false) (s : Nat) (x : Int) (far : x<lo-s) :
    evol v (T+s) x=false := by
  induction s generalizing x with
  | zero => simpa only [Nat.add_zero] using off x (by omega)
  | succ s ih =>
    change rule (evol v (T+s) (x-1)) (evol v (T+s) x) (evol v (T+s) (x+1))=false
    rw [ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    rfl

/-- Every actual restart with a white western tail excludes this mechanism,
    even if its eastern half is unrestricted. -/
theorem bounded_west (v : Int→Bool) (T : Nat) (lo : Int) (off : ∀ x<lo,evol v T x=false) :
    ¬Observations (evol v) T := by
  intro obs
  obtain ⟨_,_,_,black⟩:=western v T obs
  obtain ⟨d,large,_,on⟩:=black ((2-lo).toNat)
  rw [support v T lo off 2 _ (by omega)] at on
  contradiction

/-- The certified control mechanism cannot persist from any actual singleton age. -/
theorem singleton (T : Nat) : ¬Observations cell T := by
  intro obs
  apply bounded_west seed T (-(T:Int)) (fun x h=>by
    simpa only [evol_seed] using cell_eq_false_of_lt T x h)
  have seed_eq : evol seed=cell := funext (fun t=>funext (evol_seed t))
  rwa [seed_eq]

end Rule30Submission.ForcedReservoir
