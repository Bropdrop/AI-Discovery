import CentralFork
import ReservoirWestern

namespace Rule30Submission.ReservoirReadings
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.SourceDecoder Rule30Submission.CentralFork Rule30Submission.OverlapOrbit

def bit (n t : Nat) := n.testBit (t%12)

private theorem data (t : Nat) : field t 0=bit 845 t ∧ field t 1=bit 2677 t ∧ field t 2=bit 3158 t := by
  have e : ∀ j : Fin 12, field j.val 0=bit 845 j.val ∧ field j.val 1=bit 2677 j.val ∧
      field j.val 2=bit 3158 j.val := by decide +kernel
  simpa only [bit,field,Nat.mod_mod] using e ⟨t%12,by omega⟩

theorem center_code (t : Nat) : field t 0=bit 845 t := (data t).1

private theorem shift (n t s : Nat) : bit n (t+s)=bit n (t%12+s) := by
  unfold bit; rw [Nat.mod_add_mod]

theorem block_code (t : Nat) : block field 0 t=bit 378 t := by
  rw [extraction field update,show (0:Int)+1=1 by decide,show (0:Int)+2=2 by decide,
    (data t).2.1,(data t).1,(data (t+1)).1,(data t).2.2,shift 845 t 1]
  have q : ∀ j : Fin 12,read (bit 2677 j.val) (bit 845 j.val) (bit 845 (j.val+1))
      (bit 3158 j.val)=bit 378 j.val := by decide +kernel
  simpa only [bit,Nat.mod_mod] using q ⟨t%12,by omega⟩

theorem center_six (t : Nat) : field (t+6) 0=field t 0 := by
  rw [center_code,center_code,shift 845 t 6]
  have q : ∀ j : Fin 12,bit 845 (j.val+6)=bit 845 j.val := by decide +kernel
  simpa only [bit,Nat.mod_mod] using q ⟨t%12,by omega⟩

/-- Evolve the five rightmost inputs for the three ticks needed to compare
    two overlapping four-center windows. Outputs are four true block readings
    and the eastern-neighbor cell at the second tick. -/
private def compute (c d e f g r w z v k : Bool) :=
  let r1:=rule c r w
  let w1:=rule r w z
  let z1:=rule w z v
  let v1:=rule z v k
  let r2:=rule d r1 w1
  let w2:=rule r1 w1 z1
  let z2:=rule w1 z1 v1
  let r3:=rule e r2 w2
  let w3:=rule r2 w2 z2
  ((read r c d w,read r1 d e w1,read r2 e f w2,read r3 f g w3),r2)

private theorem geometry (u : History) (law : Genuine u) (t : Nat) :
    compute (u t 0) (u (t+1) 0) (u (t+2) 0) (u (t+3) 0) (u (t+4) 0)
      (u t 1) (u t 2) (u t 3) (u t 4) (u t 5)=
      ((block u 0 t,block u 0 (t+1),block u 0 (t+2),block u 0 (t+3)),u (t+2) 1) := by
  simp only [extraction u law,Int.zero_add,compute,show t+3=t+2+1 by omega,show t+2=t+1+1 by omega]
  simp only [law (t+1+1) 1,law (t+1+1) 2,law (t+1) 1,law (t+1) 2,law (t+1) 3,
    law t 1,law t 2,law t 3,law t 4,show (1:Int)-1=0 by decide,show (2:Int)-1=1 by decide,
    show (3:Int)-1=2 by decide,show (4:Int)-1=3 by decide,show (1:Int)+1=2 by decide,
    show (2:Int)+1=3 by decide,show (3:Int)+1=4 by decide,show (4:Int)+1=5 by decide]

private def driven (j : Nat) (r w z v k : Bool) :=
  compute (bit 845 j) (bit 845 (j+1)) (bit 845 (j+2)) (bit 845 (j+3)) (bit 845 (j+4)) r w z v k

private theorem determines (j : Nat) (r w z v k : Bool)
    (agree : (driven j r w z v k).1=(bit 378 j,bit 378 (j+1),bit 378 (j+2),bit 378 (j+3))) :
    (driven j r w z v k).2=bit 2677 (j+2) := by
  have q : ∀ p : Fin 12, ∀ r w z v k : Bool,
      (driven p.val r w z v k).1=(bit 378 p.val,bit 378 (p.val+1),bit 378 (p.val+2),bit 378 (p.val+3)) →
      (driven p.val r w z v k).2=bit 2677 (p.val+2) := by decide +kernel
  have h (s : Nat) (v : Nat) := shift v j s
  have rep : ∀v,bit v j=bit v (j%12) := by intro a; simp [bit]
  simp only [driven,h 1,h 2,h 3,h 4,rep 845,rep 378] at agree ⊢
  exact q ⟨j%12,by omega⟩ r w z v k agree

/-- This local decoder has no eastern-column input and permits arbitrary
    initial configurations. The starting phase of the reference is free. -/
theorem neighbor (u : History) (law : Genuine u) (T A : Nat)
    (c : ∀ s≤4,u (T+s) 0=field (A+s) 0)
    (b : ∀ s≤3,block u 0 (T+s)=block field 0 (A+s)) :
    u (T+2) 1=field (A+2) 1 := by
  have c' (s : Nat) (hs : s≤4) := (c s hs).trans (center_code (A+s))
  have b' (s : Nat) (hs : s≤3) := (b s hs).trans (block_code (A+s))
  have cc : u T 0=bit 845 A := by simpa using c' 0 (by decide)
  have bb : block u 0 T=bit 378 A := by simpa using b' 0 (by decide)
  have h:=geometry u law T
  rw [cc,c' 1 (by decide),c' 2 (by decide),c' 3 (by decide),c' 4 (by decide),
    bb,b' 1 (by decide),b' 2 (by decide),b' 3 (by decide)] at h
  have exact_:=determines A _ _ _ _ _ (congrArg Prod.fst h)
  exact (congrArg Prod.snd h).symm.trans (exact_.trans (data (A+2)).2.1.symm)

def Match (u : History) (T A : Nat) := ∀ s,
  u (T+s) 0=field (A+s) 0 ∧ block u 0 (T+s)=block field 0 (A+s)

theorem columns (v : Int→Bool) (T A : Nat) (match_ : Match (evol v) T A) :
    ∀ s,evol v (T+2+s) 0=field (A+2+s) 0 ∧ evol v (T+2+s) 1=field (A+2+s) 1 := by
  intro s
  have n:=neighbor (evol v) (fun _ _=>rfl) (T+s) (A+s)
    (fun i _=>by simpa only [Nat.add_assoc] using (match_ (s+i)).1)
    (fun i _=>by simpa only [Nat.add_assoc] using (match_ (s+i)).2)
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_assoc] using (match_ (2+s)).1
  · simpa only [show T+s+2=T+2+s by omega,show A+s+2=A+2+s by omega] using n

/-- The two stationary observation streams force the entire western half,
    including its spatial period 138, after landmark time T+2. -/
theorem forced_west (v : Int→Bool) (T A : Nat) (match_ : Match (evol v) T A) (d : Nat) :
    evol v (T+2) (-(d:Int))=field (A+2) (-(d:Int)) :=
  ReservoirWestern.west_at_age v (T+2) (A+2) (columns v T A match_) d

/-- Finite singleton-age certificate. No observation at any site other than
    the stationary center and its complete central block is assumed. -/
theorem singleton (T A : Nat) : ∃ s≤T+144,
    cell (T+s) 0≠field (A+s) 0 ∨ block cell 0 (T+s)≠block field 0 (A+s) := by
  by_contra! matchRows
  obtain ⟨s,bound_,change_⟩:=ReservoirWestern.singleton_pair_excluded (T+2) (A+2)
  have c:= (matchRows (s+2) (by omega)).1
  have n:=neighbor cell (fun _ _=>rfl) (T+s) (A+s)
    (fun i hi=>by simpa only [Nat.add_assoc] using (matchRows (s+i) (by omega)).1)
    (fun i hi=>by simpa only [Nat.add_assoc] using (matchRows (s+i) (by omega)).2)
  rcases change_ with a|a
  · apply a; simpa only [show T+(s+2)=T+2+s by omega,show A+(s+2)=A+2+s by omega] using c
  · apply a; simpa only [show T+s+2=T+2+s by omega,show A+s+2=A+2+s by omega] using n

end Rule30Submission.ReservoirReadings
