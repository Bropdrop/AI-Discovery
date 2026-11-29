import TrappedMorse

namespace Rule30Submission.WidthNineteen
open Ruliology.CellularAutomata Rule30GateTrap Rule30StripCertificates
open Rule30Submission.GapMorse Rule30Submission.SampleSchedule
open Rule30Submission.TrappedMorse (walk update)

/-- A strip transition system with a 26-step entry and 23-step bridges.
Both stages use the same official double step, at the width encoded by the
length of the initial row, with bit 0 then bit 1 of each exterior command. -/
structure Schedule where
  entry : List Bool
  anchor : Bool → List Bool
  approach : List Nat
  bridge : Bool → Bool → List Nat

private def readWord (s : List Bool) (w : List Nat) := walk s (fun t => w.getD t 0)

def certified (S : Schedule) :=
  readWord S.entry S.approach 26 = S.anchor false ∧ ∀ b c : Bool,
    readWord (S.anchor b) (S.bridge b c) 23 = S.anchor c ∧
    ∀ i : Fin 23, (readWord (S.anchor b) (S.bridge b c) i.val).headD false = tile b i

def commands (S : Schedule) (f : Nat → Bool) (t : Nat) :=
  if t<26 then S.approach.getD t 0 else
  let k := (t-26)/23
  (S.bridge (f k) (f (k+1))).getD ((t-26)%23) 0

def trace (S : Schedule) (f : Nat → Bool) := walk S.entry (commands S f)

private theorem agreePrefix (s : List Bool) (v w : Nat → Nat) (t : Nat)
    (h : ∀ k < t, v k = w k) : walk s v t = walk s w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [walk,walk,ih (fun k hk => h k (by omega)),h t (by omega)]

private theorem bridgeRun (S : Schedule) (f : Nat → Bool) (k : Nat)
    (entry : trace S f (26+23*k) = S.anchor (f k)) (r : Nat) (hr : r≤23) :
    trace S f (26+23*k+r) = readWord (S.anchor (f k)) (S.bridge (f k) (f (k+1))) r := by
  induction r with
  | zero => exact entry
  | succ r ih =>
    change update (trace S f (26+23*k+r)) (commands S f (26+23*k+r)) =
      update (readWord _ _ r) _
    rw [ih (by omega)]
    simp [commands,show ¬26+23*k+r<26 by omega,show (26+23*k+r-26)/23=k by omega,
      show (26+23*k+r-26)%23=r by omega]

/-- A certificate for a finite collection of four bridges realizes a single
chronological execution for any infinite choice of the two tiles. -/
theorem realizes (S : Schedule) (cert : certified S) (f : Nat → Bool) (start : f 0=false) (n : Nat) :
    (trace S f (26+n)).headD false = tile (f (n/23)) (n%23) := by
  have starts (k : Nat) : trace S f (26+23*k) = S.anchor (f k) := by
    induction k with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,start,←cert.1]
      exact agreePrefix S.entry (commands S f) _ 26 (fun i h => by simp [commands,h])
    | succ k ih =>
      have h := bridgeRun S f k ih 23 (by decide)
      rw [(cert.2 (f k) (f (k+1))).1] at h
      simpa only [show 26+23*k+23=26+23*(k+1) by omega] using h
  let k := n/23
  let r := n%23
  have hr : r<23 := Nat.mod_lt n (by decide)
  have h := bridgeRun S f k (starts k) r (by omega)
  have data := (cert.2 (f k) (f (k+1))).2 ⟨r,hr⟩
  rw [←h] at data
  simpa only [show 26+23*k+r=26+n by dsimp [k,r]; omega] using data

def row19 (v : Nat) : List Bool := seg (fun j => v.testBit j) 19

def witness : Schedule where
  entry := row19 311559
  anchor b := row19 (if b then 871 else 5527)
  approach := [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,1,2,1,0,0,0,0]
  bridge b c := match b,c with
    | false,false => [2,0,0,0,0,2,0,1,3,0,1,0,0,1,0,0,1,0,1,0,0,0,0]
    | false,true  => [2,0,0,0,0,2,0,1,3,0,0,1,0,0,0,0,0,1,0,1,1,0,0]
    | true,false  => [0,0,1,0,0,0,1,2,0,0,0,0,1,1,0,0,1,2,1,0,0,0,0]
    | true,true   => [0,0,1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,1,0,1,1,0,0]

set_option maxRecDepth 6000 in
theorem legal_bridges : certified witness := by
  unfold certified
  decide +kernel

/-- Column 19 obeys Rule 30 at both ticks, since the free exterior is now cell
20. The reachable continuation nevertheless produces the same early-repeat
counterword starting 26 double steps after the supplied entry window. -/
theorem width19_control :
    trace witness tm 0 = row19 311559 ∧
    (∀ t, trace witness tm (t+1) = step2 (trace witness tm t)
      ((commands witness tm t).testBit 0) ((commands witness tm t).testBit 1)) ∧
    (∀ t, (trace witness tm (26+t)).headD false = gate t) := by
  refine ⟨rfl,fun _ => rfl,fun t => realizes witness legal_bridges tm ?_ t⟩
  rw [tm]; decide

end Rule30Submission.WidthNineteen
