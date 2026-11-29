import Region
import R019

namespace Rule30Submission.IsolatorMirror
open Ruliology.CellularAutomata.Rule30Jen
open Rule30Submission.Region Rule30Submission.Scale Rule30Submission.SourceMemory

def hidden (q : Nat→Field) (t : Nat) := xor (q t (-3)) (q (t+1) (-2))

private def single (u : Nat→Bool) (t : Nat) : Field := fun x=>decide (x=3) && u t

def paired (u : Nat→Bool) (t : Nat) := add (single u t) (reflect (single u) t)

/-- Independent source schedules can carry any protected stream with every
    center source readout zero, even with arbitrary radial time-dependent masks. -/
theorem silence (u : Nat→Bool) (keep : Nat→Int→Bool) (symm : ∀ t x,keep t (-x)=keep t x)
    (t d : Nat) : response (fun s x => keep s x && paired u s x) d t 0=false := by
  let a : Nat→Field := fun s x=>keep s x && single u s x
  have e : (fun s x=>keep s x && paired u s x)=fun s=>add (a s) (reflect a s) := by
    funext s x
    simp only [a,paired,add,reflect,symm]
    cases keep s x <;> rfl
  rw [e,Region.linear,Region.reflection,Int.neg_zero,Bool.xor_self]

theorem arbitrary (u : Nat→Bool) : hidden (paired u)=u := by
  funext t; simp [hidden,paired,add,reflect,single]

/-- A temporal filter with its last tap normalized to one. -/
def applyFilter (m : Nat) (coeff f : Nat→Bool) (t : Nat) :=
  xor (parity (fun i=>coeff i && f (t+i)) m) (f (t+m))

private def force (m : Nat) (coeff target : Nat→Bool) (n : Nat) : Bool :=
  if _h : m≤n then
    xor (target (n-m))
      (parity (fun i=> if _hi : i<m then coeff i && force m coeff target (n-m+i) else false) m)
  else false
termination_by n

private theorem parity_congr (k : Nat) (f g : Nat→Bool) (same : ∀ i<k,f i=g i) :
    parity f k=parity g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [parity,parity,ih (fun i hi=>same i (by omega)),same k (by omega)]

theorem onto (m : Nat) (coeff target : Nat→Bool) :
    ∃ f, applyFilter m coeff f=target := by
  refine ⟨force m coeff target,?_⟩
  funext t
  rw [applyFilter,force.eq_1 m coeff target (t+m)]
  simp only [dite_eq_ite,Nat.le_add_left,ite_true,Nat.add_sub_cancel]
  have e := parity_congr m
    (fun i=>if i<m then coeff i && force m coeff target (t+i) else false)
    (fun i=>coeff i && force m coeff target (t+i)) (by intro i hi; simp [hi])
  rw [e]
  simp [Bool.xor_left_comm]

theorem filtered_obstruction (m : Nat) (coeff : Nat→Bool) :
    ∃ q : Nat→Field, (∀ d t,response q d t 0=false) ∧
      ¬EventuallyPeriodic (applyFilter m coeff (hidden q)) := by
  obtain ⟨f,h⟩:=onto m coeff (Blocks.lag 1 Filter.g)
  refine ⟨paired f,?_,?_⟩
  · intro d t; simpa using silence f (fun _ _=>true) (by simp) t d
  · rw [arbitrary,h]; exact Filter.signature_nonperiodic

end Rule30Submission.IsolatorMirror
