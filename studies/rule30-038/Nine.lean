import R037
import Ruliology.CellularAutomata.Rule30DrivenPrefix

namespace Rule30Submission.NineWhite
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30DrivenPrefix

/-- Low bit at position -21. The eastern occupied sites are exactly 3,4,5. -/
def bits : Nat := 0x7355b01

def initial (x : Int) : Bool :=
  if x < -21 then false else bits.testBit (x+21).toNat

private theorem read (t j : Nat) (cone : t≤j) :
    (packed (fun _ => false) bits t).testBit j=evol initial t ((j:Int)-21) := by
  induction t generalizing j with
  | zero =>
    simp only [packed,evol,initial,ite_eq_right (by omega : ¬(j:Int)-21 < -21),
      sub_add_cancel,Int.toNat_natCast]
  | succ t ih =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [packed,step_bit,evol]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,ih k (by omega),
      ih (k+1) (by omega),ih (k+1+1) (by omega),rule]
    rw [show (k.succ:Int)-21-1=(k:Int)-21 by omega,
      show (k.succ:Int)-21+1=((k+1+1:Nat):Int)-21 by omega]

/-- This explicit finite seed lies in [-21,5], with exactly the three
prescribed positive sites occupied. -/
theorem support :
    (∀ x : Int, x < -21 ∨ 5<x → initial x=false) ∧
    (∀ x : Int, 0<x → initial x=decide (x=3 ∨ x=4 ∨ x=5)) := by
  have right (x : Int) (far : 5<x) : initial x=false := by
    rw [initial,ite_eq_right (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : bits<2^27)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  constructor
  · rintro x (l|r)
    · exact ite_eq_left l
    · exact right x r
  · intro x pos
    by_cases small : x≤5
    · interval_cases x <;> decide
    · rw [right x (by omega),decide_eq_false (by omega)]

/-- The finite-seed center is black exactly at 0, 10 and 20 through time
21. After two nine-white gaps, the first three eastern sites are 010. -/
theorem two_nines :
    (∀ t : Nat, t≤21 → evol initial t 0=decide (t%10=0)) ∧
    (evol initial 21 1=false ∧ evol initial 21 2=true ∧ evol initial 21 3=false) := by
  have timetable : ∀ t : Fin 22, (packed (fun _ => false) bits t.val).testBit 21=
      decide (t.val%10=0) := by decide +kernel
  constructor
  · intro t cap
    exact (read t 21 cap).symm.trans (timetable ⟨t,by omega⟩)
  · exact ⟨(read 21 22 (by decide)).symm.trans (by decide +kernel),
      (read 21 23 (by decide)).symm.trans (by decide +kernel),
      (read 21 24 (by decide)).symm.trans (by decide +kernel)⟩

end Rule30Submission.NineWhite
