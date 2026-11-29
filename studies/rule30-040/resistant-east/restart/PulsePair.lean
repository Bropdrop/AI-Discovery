import Ruliology.CellularAutomata.Rule30GateTrap

namespace Rule30Submission.PulsePair
open Ruliology.CellularAutomata Rule30GateTrap Rule30PeriodTwoSideways

/-- Nearest site first. The fifth cell and the sixth are complementary. -/
def shape (fifth : Bool) : List Bool := [true,true,true,false,fifth,!fifth]

private def recognized (w : List Bool) := !w.headD false ||
  (w.take 6 == shape false || w.take 6 == shape true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem table : trap.all (allSucc recognized) = true := by decide +kernel

/-- A purely local nonlinear identity. Starting with 1110, the fifth eastern
cell alone fixes the first eastern cell six elementary ticks later. -/
theorem six_tick_read (e f : Bool) (rest : List Bool) (a b c d g h : Bool) :
    (step2 (step2 (step2 (true::true::true::false::e::f::rest) a b) c d) g h).headD false = e := by
  cases rest with
  | nil => cases e <;> cases f <;> cases a <;> rfl
  | cons j r => cases e <;> cases f <;> cases j <;> rfl

/-- Every legal trap step leading to a kick gives one of the two spatial
patterns, regardless of both exterior choices in that step. -/
theorem successors {w : List Bool} (member : w ∈ trap) (a b : Bool)
    (kick : (step2 w a b).headD false = true) :
    (step2 w a b).take 6 = shape false ∨ (step2 w a b).take 6 = shape true := by
  have h := allSucc_spec (List.all_eq_true.1 table w member) a b
  unfold recognized at h
  rw [kick] at h
  simpa using h

private theorem decode (R : Nat → Bool) (s : Nat) (v : Bool)
    (pat : (win R (2*s+1)).take 6=shape v) : u R (s+3) = v := by
  let t := 2*s+1
  have rewriteWin : win R t = shape v ++ (win R t).drop 6 := by
    have h := List.take_append_drop 6 (win R t)
    change (win R t).take 6 = shape v at pat
    rw [pat] at h
    exact h.symm
  obtain ⟨a,b,h1⟩ := win_step2 R t (by dsimp [t]; omega)
  obtain ⟨c,d,h2⟩ := win_step2 R (t+2) (by dsimp [t]; omega)
  obtain ⟨g,h,h3⟩ := win_step2 R (t+2+2) (by dsimp [t]; omega)
  rw [u_eq_head,show 2*(s+3)+1=t+2+2+2 by dsimp [t]; omega,h3,h2,h1]
  rw [rewriteWin]
  exact six_tick_read _ _ _ _ _ _ _ _ _

/-- At every kick strictly later than trap entry the complete six-cell word
reads 111010 for a gap of three and 111001 for a gap of five. -/
theorem at_kick (R : Nat → Bool) (start s : Nat) (entry : win R (2*start+1) ∈ trap)
    (later : start < s) (kick : u R s=true) :
    (win R (2*s+1)).take 6 = shape (u R (s+3)) ∧
    u R (s+1) = false ∧ u R (s+2) = false ∧
    (u R (s+3)=false → u R (s+4)=false ∧ u R (s+5)=true) := by
  let t := 2*start+1
  have gap := gaps_of_entry R (by dsimp [t]; omega : t%2=1) entry s (by dsimp [t]; omega) kick
  have prev := win_mem_trap R (by dsimp [t]; omega : t%2=1) entry (s-start-1)
  have ht : t+2*(s-start-1)+2=2*s+1 := by dsimp [t]; omega
  have obs := win_next R table (t:=t+2*(s-start-1)) (by dsimp [t]; omega) prev
  rw [ht] at obs
  rw [u_eq_head] at kick
  have choice : (win R (2*s+1)).take 6=shape false ∨ (win R (2*s+1)).take 6=shape true := by
    unfold recognized at obs
    rw [kick] at obs
    simpa using obs
  refine ⟨?_,?_⟩
  · rcases choice with f | f <;> rw [decode _ _ _ f] <;> exact f
  · rcases gap with ⟨z1,z2,b⟩ | ⟨z1,z2,z3,z4,b⟩
    · exact ⟨z1,z2,fun h => by rw [b] at h; contradiction⟩
    · exact ⟨z1,z2,fun _ => ⟨z4,b⟩⟩

/-- On the actual driven empty east, the characterization applies at every
kick after white sample 146, without a last observation age. -/
theorem empty_kick (s : Nat) (later : 146<s) (kick : u empty s=true) :
    (win empty (2*s+1)).take 6 = shape (u empty (s+3)) ∧
    u empty (s+1)=false ∧ u empty (s+2)=false ∧
    (u empty (s+3)=false → u empty (s+4)=false ∧ u empty (s+5)=true) :=
  at_kick empty 146 s entry_empty later kick

open Rule30ZeroBoundary

private def wall (v : Bool) (i : Nat) := [false,true,true,true,true,true,!v].getD i false

/-- At a mature kick, the eastern six-cell word and the western seven-cell
word read the same last bit on the very same row. The other first six
western cells (closest first) read 011010 at every such kick. -/
theorem coupled_words (R : Nat → Bool) (start s : Nat) (entry : win R (2*start+1) ∈ trap)
    (later : start < s) (kick : u R s=true) :
    let v:= u R (s+3)
    (win R (2*s+1)).take 6 = shape v ∧
    List.ofFn (fun j : Fin 7 => zrow (Psi R) (2*s+1) (j.val+1)) =
        [false,true,true,false,true,false,!v] := by
  dsimp only
  obtain ⟨east,z₁,z₂,_⟩ := at_kick R start s entry later kick
  refine ⟨east,?_⟩
  have ev (i : Nat) : zrow (Psi R) (2*s+1+(2*i+1)) 1=true := by
    rw [show 2*s+1+(2*i+1)=2*(s+i+1) by omega]
    exact Psi_inX R _
  have od (i : Nat) : zrow (Psi R) (2*s+1+2*i) 1 = !u R (s+i) := by
    rw [show 2*s+1+2*i=2*(s+i)+1 by omega]
    exact Psi_free _ _
  have agree (j : Nat) (hj : j<7) : zrow (Psi R) (2*s+1+j) 1=wall (u R (s+3)) j := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    · exact (od 0).trans (by simp [kick,wall])
    · exact ev 0
    · exact (od 1).trans (by rw [z₁];rfl)
    · exact ev 1
    · exact (od 2).trans (by rw [z₂];rfl)
    · exact ev 2
    · exact od 3
  have read (i : Fin 7) : zrow (Psi R) (2*s+1) (i.val+1) = recon (wall (u R (s+3))) (i.val+1) 0 := by
    rw [history_eq_recon]
    rw [show 2*s+1=0+(2*s+1) by omega, recon_shift]
    apply recon_local
    intro j hj
    simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using agree j (by omega)
  have words := congrArg List.ofFn (funext read)
  apply words.trans
  cases u R (s+3) <;> decide +kernel

end Rule30Submission.PulsePair
