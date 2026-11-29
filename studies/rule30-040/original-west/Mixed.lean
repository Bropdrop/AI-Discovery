import Origin
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

namespace Rule30Submission.MixedReset
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30PeriodTwoSideways
open Rule30FiniteBlackRuns (rowAt length_rowAt stepRow_rowAt)
open Rule30BlackRuns (stepRow)

private def sweep : List Bool → List Bool → List Bool
  | [],r => r
  | b::bs,r => sweep bs (stepRow b r)

private theorem sweep_at (x : Int → Bool) (bs : List Bool) (t n : Nat)
    (drive : ∀ k<bs.length, evol x (t+k) 0=bs.getD k false) :
    sweep bs (rowAt x t 1 (n+bs.length))=rowAt x (t+bs.length) 1 n := by
  induction bs generalizing t with
  | nil => simp [sweep]
  | cons b bs ih =>
    have head := drive 0 (by simp)
    simp only [Nat.add_zero,List.getD_cons_zero] at head
    have v := stepRow_rowAt x t (n+bs.length) 1
    rw [show (1:Int)-1=0 by decide,head] at v
    simp only [List.length_cons,sweep,←Nat.add_assoc n bs.length 1,v]
    rw [ih (t+1) (fun k hk => by
      have h := drive (k+1) (by simp;omega)
      simpa only [List.getD_cons_succ,show t+(k+1)=t+1+k by omega] using h),
      show t+1+bs.length=t+(bs.length+1) by omega]

def motif : List Bool := [false,true,true,false,false,false]

private theorem finite_core : (allLists 8).all (fun w => sweep motif w != [false,false])=true := by decide +kernel

/-- After the six-tick drive 011000 at least one of the nearest two eastern
sites is black, for every eastern input. The next drive bit therefore fixes
site +1 to its complement. -/
theorem mixed_reset (x : Int → Bool) (t : Nat)
    (drive : ∀ k<6, evol x (t+k) 0=motif.getD k false) :
    (evol x (t+6) 1 || evol x (t+6) 2)=true ∧ evol x (t+7) 1=(!(evol x (t+6) 0)) := by
  have mem : rowAt x t 1 8 ∈ allLists 8 := by
    have m := mem_allLists (rowAt x t 1 8);rwa [length_rowAt] at m
  have checked := bne_iff_ne.mp (List.all_eq_true.1 finite_core _ mem)
  rw [show sweep motif (rowAt x t 1 8)=rowAt x (t+6) 1 2 from sweep_at x motif t 2 drive] at checked
  change [evol x (t+6) 1,evol x (t+6) 2]≠[false,false] at checked
  have on : (evol x (t+6) 1 || evol x (t+6) 2)=true := by
    cases a : evol x (t+6) 1 <;> cases b : evol x (t+6) 2 <;> simp_all
  refine ⟨on,?_⟩
  change xor (evol x (t+6) 0) (evol x (t+6) 1 || evol x (t+6) 2)=_
  rw [on];cases evol x (t+6) 0 <;> rfl

/-- The same six-tick trigger followed by white ticks synchronizes the gate
for an arbitrarily long white extension, without a nine-black shield. -/
theorem white_extension (x : Int → Bool) (t n : Nat)
    (drive : ∀ k<6, evol x (t+k) 0=motif.getD k false)
    (pale : ∀ k≤n, evol x (t+6+k) 0=false) : evol x (t+7+n) 1=true := by
  have first := (mixed_reset x t drive).2
  have h0 := pale 0 (by omega)
  simp only [Nat.add_zero] at h0
  rw [h0] at first
  apply Rule30FiniteBlackRuns.black_stays x 0 (t+7) n _ first n (by omega)
  intro k hk
  simpa only [show t+6+(k+1)=t+7+k by omega] using pale (k+1) (by omega)

/-- With Rule 150, initial eastern sites 1 and 4 black give two white
nearby sites after precisely the same six driver ticks. -/
theorem linear_mixed_control :
    let step (r : Nat) (b : Bool) := ((r <<< 1) ||| b.toNat) ^^^ r ^^^ (r >>> 1)
    (motif.foldl step 9)%4=0 := by decide +kernel

end Rule30Submission.MixedReset
