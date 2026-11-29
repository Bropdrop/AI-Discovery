import PhaseExclusion
import Quantitative

namespace Rule30Submission.PhaseCapacity
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission PhaseExclusion

/-- The first bit and k disjoint three-bit blocks, encoded from west to east. -/
def bits {k : Nat} (b : Bool) (w : Fin k → Fin 8) : Nat → Bool
  | 0 => b
  | j+1 => if h : j/3<k then (w ⟨j/3,h⟩).val.testBit (j%3) else false

/-- The entire word occurs at some sample immediately after the given phase
of the centered singleton. Every recurrent word in particular occurs. -/
def occurs (N P k : Nat) (b : Bool) (w : Fin k→Fin 8) : Prop :=
  ∃ n, ∀ j<1+3*k, evol seed (N+1+n*P) ((0:Int)+j+1)=bits b w j

private theorem at_block {k : Nat} (b : Bool) (w : Fin k→Fin 8)
    (i : Fin k) (r : Nat) (hr : r<3) :
    bits b w (3*i.val+r+1)=(w i).val.testBit r := by
  have rem : (3*i.val+r)%3=r := by omega
  have idx : (3*i.val+r)/3=i.val := by omega
  simp only [bits,rem,idx,dite_eq_left i.isLt]

private theorem flip {k : Nat} (w : Fin k→Fin 8) (n : Nat) (a b : Bool) :
    readback (bits false w) (n+1) a b ≠ readback (bits true w) (n+1) a b := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> simp [readback,bits]
  | succ n ih => exact ih _ _

/-- A 010 anywhere among the disjoint suffix blocks makes the two possible
first bits mutually exclusive at a fixed predecessor-center phase. -/
theorem exclusion (N P k : Nat) (w : Fin k→Fin 8)
    (per : ∀ t≥N, cell (t+P) 0=cell t 0) (found : ∃ i, w i=2) :
    ¬(occurs N P k false w ∧ occurs N P k true w) := by
  obtain ⟨i,hit⟩ := found
  have actualPeriod : ∀ t≥N, evol seed (t+P) 0=evol seed t 0 := by simpa only [evol_seed] using per
  have recover_ (b : Bool) (yes : occurs N P k b w) :
      readback (bits b w) (3*i.val+1) true false=evol seed N 0 := by
    obtain ⟨n,saw⟩ := yes
    have bit (r : Nat) (hr : r<3) := at_block b w i r hr
    simp only [hit] at bit
    apply phase_readback seed N P n 0 _ _ 0 (1+3*k) actualPeriod (by have h:=i.isLt; omega) saw
    · exact (bit 0 (by decide)).trans (by decide)
    · exact (bit 2 (by decide)).trans (by decide)
    · intro j hj
      have eq : j=0 := by omega
      subst j
      exact (bit 1 (by decide)).trans (by decide)
  rintro ⟨f,t⟩
  exact flip w (3*i.val) true false ((recover_ false f).trans (recover_ true t).symm)

noncomputable def admitted (N P k : Nat) : Finset (Bool × (Fin k→Fin 8)) := by
  classical
  exact Finset.univ.filter fun z=>occurs N P k z.1 z.2

/-- Finite upper bound for all singleton phase words, including transient
occurrences after N. It holds for either color of the preceding center. -/
theorem capacity (N P k : Nat) (per : ∀ t≥N, cell (t+P) 0=cell t 0) :
    (admitted N P k).card ≤ 8^k+7^k := by
  classical
  exact Quantitative.block_count k 2 (occurs N P k) (fun w hw=>exclusion N P k w per hw)

end Rule30Submission.PhaseCapacity
