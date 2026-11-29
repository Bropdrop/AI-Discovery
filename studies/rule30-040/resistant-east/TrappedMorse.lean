import SampleSchedule
import Ruliology.CellularAutomata.Rule30Certificates.GateTrap

namespace Rule30Submission.TrappedMorse
open Ruliology.CellularAutomata Rule30GateTrap Rule30StripCertificates
open Rule30Submission.GapMorse Rule30Submission.SampleSchedule

/-- Site 1 is the low bit, and site 18 the highest bit. -/
def row18 (v : Nat) : List Bool := seg (fun j => v.testBit j) 18
def state (b : Bool) := row18 (if b then 871 else 5527)

/-- Bit 0 supplies the white-tick exterior, bit 1 the following black-tick exterior. -/
def update (s : List Bool) (c : Nat) := step2 s (c.testBit 0) (c.testBit 1)

private def approach : List Nat :=
  [0,0,0,0,0,0,0,0,0,0,2,0,0,1,0,1,0,1,1,2,0,2,0,1,1,0]

private def bridge : Bool → Bool → List Nat
  | false,false => [0,1,0,0,0,0,1,0,0,1,2,0,1,1,0,0,1,0,2,0,1,1,0]
  | false,true  => [0,1,0,0,0,0,1,0,0,1,0,0,1,0,0,0,0,1,1,0,0,1,0]
  | true,false  => [0,0,1,2,0,0,2,0,1,2,0,1,0,0,1,1,2,0,2,0,1,1,0]
  | true,true   => [0,0,1,2,0,0,2,0,1,0,0,0,0,0,1,2,0,1,1,0,0,1,0]

def walk (s : List Bool) (input : Nat → Nat) : Nat → List Bool
  | 0 => s
  | n+1 => update (walk s input n) (input n)

private def readWord (s : List Bool) (w : List Nat) := walk s (fun t => w.getD t 0)

private theorem entry_ok : readWord (row18 49415) approach 26 = state false := by decide +kernel

set_option maxRecDepth 6000 in
private theorem bridges_ok : ∀ b c : Bool,
    readWord (state b) (bridge b c) 23 = state c ∧
    ∀ i : Fin 23, (readWord (state b) (bridge b c) i.val).headD false = tile b i := by
  decide +kernel

/-- Select a single coherent right boundary schedule. Each complete block is
determined by the tile now and the tile next. -/
def command (f : Nat → Bool) (t : Nat) :=
  if t<26 then approach.getD t 0 else
  let k := (t-26)/23
  (bridge (f k) (f (k+1))).getD ((t-26)%23) 0

def field (f : Nat → Bool) := walk (row18 49415) (command f)

private theorem approach_eq (f : Nat → Bool) (t : Nat) (ht : t≤26) :
    field f t = readWord (row18 49415) approach t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change update (field f t) (command f t) = update (readWord _ _ t) _
    rw [ih (by omega)]
    simp [command,show t<26 by omega]

private theorem follow_block (f : Nat → Bool) (k : Nat)
    (entry : field f (26+23*k) = state (f k)) (r : Nat) (hr : r≤23) :
    field f (26+23*k+r) = readWord (state (f k)) (bridge (f k) (f (k+1))) r := by
  induction r with
  | zero => change field f (26+23*k) = state (f k); exact entry
  | succ r ih =>
    change update (field f (26+23*k+r)) (command f (26+23*k+r)) =
      update (readWord _ _ r) _
    rw [ih (by omega)]
    simp [command,show ¬26+23*k+r<26 by omega,show (26+23*k+r-26)/23=k by omega,
      show (26+23*k+r-26)%23=r by omega]

private theorem block_starts (f : Nat → Bool) (base : f 0=false) (k : Nat) :
    field f (26+23*k) = state (f k) := by
  induction k with
  | zero => simp [base,approach_eq,entry_ok]
  | succ k ih =>
    have h := follow_block f k ih 23 (by decide)
    rw [(bridges_ok (f k) (f (k+1))).1] at h
    simpa only [show 26+23*k+23=26+23*(k+1) by omega] using h

/-- Every infinite binary continuation starting in tile zero is realized with
one coherent exterior-input sequence on the exact 18-column strip. -/
theorem strip_realizes (f : Nat → Bool) (start : f 0=false) (n : Nat) :
    (field f (26+n)).headD false = tile (f (n/23)) (n%23) := by
  let k := n/23
  let r := n%23
  have hr : r<23 := Nat.mod_lt n (by decide)
  have h := follow_block f k (block_starts f start k) r (by omega)
  have cert := (bridges_ok (f k) (f (k+1))).2 ⟨r,hr⟩
  rw [← h] at cert
  simpa only [show 26+23*k+r=26+n by dsimp [k,r]; omega] using cert

/-- From the entry window the exact sampled counterword starts 26 white slots
later. The double step updates every interior cell first with white, then black
center, using the indicated two exterior bits of the single boundary schedule. -/
theorem entry_to_morse :
    field tm 0 = row18 49415 ∧
    (∀ t, field tm (t+1)=step2 (field tm t) ((command tm t).testBit 0) ((command tm t).testBit 1)) ∧
    (∀ t, (field tm (26+t)).headD false=gate t) := by
  refine ⟨rfl,fun _ => rfl,fun t => strip_realizes tm ?_ t⟩
  rw [tm]; decide

end Rule30Submission.TrappedMorse
