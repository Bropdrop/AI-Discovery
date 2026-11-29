import NestTransfer
import Region

namespace Rule30Submission.MaskFlux
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.NestTransfer

def mask (q : Nat→Field) (t : Nat) (x : Int) :=
  if |x|≤(t:Int) then q t x else false
def plus (q v : Nat→Field) (t : Nat) := add (q t) (v t)
def edge (u v : Nat→Bool) (t : Nat) (x : Int) :=
  xor (decide (x=(t:Int)) && u t) (decide (x= -(t:Int)) && v t)
def outR (q : Nat→Field) (t : Nat) := q (2*t) (2*(t:Int)+1)
def outL (q : Nat→Field) (t : Nat) := q (2*t) (-(2*(t:Int))-1)

theorem linear (q v : Nat→Field) :
    effective (plus q v) 0 0=plus (effective q 0 0) (effective v 0 0) := by
  funext t x; exact Region.linear q v 2 _ _

/-- All fine-to-coarse mask defects sit precisely on the pair of coarse
    boundary rays. At elapsed zero both end at the origin and add modulo two. -/
theorem step (q : Nat→Field) :
    effective (mask q) 0 0=plus (mask (effective q 0 0)) (edge (outR q) (outL q)) := by
  funext t x
  simp only [effective,zero_add,NestTransfer.block,plus,add,mask,L,three,edge,outR,outL]
  push_cast
  have m : |2*x|≤2*(t:Int) ↔ |x|≤(t:Int) := by rw [abs_le,abs_le]; omega
  have m' : |2*x|≤2*(t:Int)+1 ↔ |x|≤(t:Int) := by rw [abs_le,abs_le]; omega
  have l : |2*x-1|≤2*(t:Int) ↔ |x|≤(t:Int) ∧ x≠ -(t:Int) := by rw [abs_le,abs_le]; omega
  have r : |2*x+1|≤2*(t:Int) ↔ |x|≤(t:Int) ∧ x≠ (t:Int) := by rw [abs_le,abs_le]; omega
  simp only [m,m',l,r]
  by_cases a : |x|≤(t:Int)
  · by_cases b : x=(t:Int) <;> by_cases c : x= -(t:Int)
    all_goals simp [a,b,c,Bool.xor_left_comm,Bool.xor_comm] at *
    all_goals simp_all
  · have b : x≠(t:Int) := by intro e; apply a; rw [abs_le]; omega
    have c : x≠ -(t:Int) := by intro e; apply a; rw [abs_le]; omega
    simp [a,b,c]

/-- Exact evolution of both edge rays under compression. Every sampled point
    on an odd fine edge misses the even spatial sublattice. -/
theorem edge_step (u v : Nat→Bool) :
    effective (edge u v) 0 0=edge (fun t=>u (2*t)) (fun t=>v (2*t)) := by
  funext t x
  simp only [effective,zero_add,NestTransfer.block,L,three,edge]
  push_cast
  simp only [decide_eq_false (show 2*x≠2*(t:Int)+1 by omega),
    decide_eq_false (show 2*x≠ -(2*(t:Int)+1) by omega),
    decide_eq_false (show 2*x-1≠2*(t:Int) by omega),
    decide_eq_false (show 2*x-1≠ -(2*(t:Int)) by omega),
    decide_eq_false (show 2*x+1≠2*(t:Int) by omega),
    decide_eq_false (show 2*x+1≠ -(2*(t:Int)) by omega),
    show 2*x=2*(t:Int) ↔ x=(t:Int) by omega,
    show 2*x= -(2*(t:Int)) ↔ x= -(t:Int) by omega,
    Bool.false_and,Bool.false_xor,Bool.xor_false]

end Rule30Submission.MaskFlux
