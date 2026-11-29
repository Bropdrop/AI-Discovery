import Origin
import Ruliology.CellularAutomata.Rule30DrivenPrefix
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

namespace Rule30Submission.Inverse
open Ruliology.CellularAutomata Rule30Realization Rule30Jen

/-- Check the guessed +1 column against the driven east. The nonnegative tests
force eager evaluation of each packed row in the kernel. -/
def eastOK (C E : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,row =>
    let next := Rule30DrivenPrefix.step (C.testBit t) row
    if row.testBit 0=E.testBit t ∧ Nat.ble 0 next=true then eastOK C E n (t+1) next else false

private theorem east_sound (x : Int → Bool) (C E : Nat) (n t row : Nat)
    (r : ∀ j : Nat, row.testBit j = evol x t ((j:Int)+1))
    (drive : ∀ i<n, C.testBit (t+i)=evol x (t+i) 0) (ok : eastOK C E n t row=true) :
    ∀ i<n, E.testBit (t+i)=evol x (t+i) 1 := by
  induction n generalizing t row with
  | zero => omega
  | succ n ih =>
    let next := Rule30DrivenPrefix.step (C.testBit t) row
    have first : row.testBit 0=E.testBit t := by
      by_contra h
      simp only [eastOK,h,false_and,ite_false,Bool.false_eq_true] at ok
    have go : eastOK C E n (t+1) next=true := by simpa [eastOK,first,next,Nat.ble_eq_true_of_le] using ok
    have input := drive 0 (by omega)
    simp only [Nat.add_zero] at input
    have r' (j : Nat) : next.testBit j=evol x (t+1) ((j:Int)+1) := by
      rw [show next=Rule30DrivenPrefix.step (C.testBit t) row by rfl,Rule30DrivenPrefix.step_bit]
      cases j with
      | zero => simp [evol,rule,input,r]
      | succ j =>
        simp [evol,rule,r,Nat.cast_succ,Int.add_assoc]
        congr 1
        omega
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero,Nat.cast_zero,Int.zero_add] using first.symm.trans (r 0)
    | succ i =>
      have v := ih (t+1) next r' (fun k hk => by
        simpa only [show t+1+k=t+(k+1) by omega] using drive (k+1) (by omega)) go i (by omega)
      simpa only [show t+1+i=t+(i+1) by omega] using v

/-- At each depth read the age-zero bit, then take the exact western inverse.
The lower time bit of W at index k is the claimed original cell at depth k. -/
def westOK (W : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | n+1,k,e,c =>
    let next := (c >>> 1) ^^^ (c ||| e)
    if c.testBit 0=W.testBit k ∧ Nat.ble 0 next=true then westOK W n (k+1) c next else false

private theorem west_sound (x : Int → Bool) (W n k e c : Nat) (p : Int)
    (ce : ∀ t<n, c.testBit t=evol x t p) (ri : ∀ t<n, e.testBit t=evol x t (p+1))
    (ok : westOK W n k e c=true) : ∀ i<n, W.testBit (k+i)=x (p-(i:Int)) := by
  induction n generalizing k e c p with
  | zero => omega
  | succ n ih =>
    let next := (c >>> 1) ^^^ (c ||| e)
    have first : c.testBit 0=W.testBit k := by
      by_contra h
      simp only [westOK,h,false_and,ite_false,Bool.false_eq_true] at ok
    have go : westOK W n (k+1) c next=true := by simpa [westOK,first,next,Nat.ble_eq_true_of_le] using ok
    have left (t : Nat) (ht : t<n) : next.testBit t=evol x t (p-1) := by
      simp only [next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
      rw [show 1+t=t+1 by omega,ce (t+1) (by omega),ce t (by omega),ri t (by omega)]
      exact (Rule30FiniteConfigs.evol_left x t p).symm
    intro i hi
    cases i with
    | zero => simpa [evol] using first.symm.trans (ce 0 (by omega))
    | succ i =>
      have v := ih (k+1) c next (p-1) left (fun t ht => by simpa using ce t (by omega)) go i (by omega)
      simpa only [show k+1+i=k+(i+1) by omega,show p-1-(i:Int)=p-((i+1:Nat):Int) by omega] using v

/-- Audit the eastern trace without evaluating even one western column. -/
theorem checked_east (T P H C E : Nat)
    (driver : ∀ t<H, C.testBit t=Rule30Submission.Origin.word T P t)
    (ok : eastOK C E H 0 0=true) :
    ∀ t<H, E.testBit t=evol (Rule30Submission.Origin.root T P) t 1 := by
  let x := Rule30Submission.Origin.root T P
  have ce (t : Nat) (ht : t<H) : C.testBit t=evol x t 0 :=
    (driver t ht).trans (Rule30Submission.Origin.exact_trace T P t).symm
  have out := east_sound x C E H 0 0 (fun j => by
    simp only [Nat.zero_testBit,evol];exact (Rule30Submission.Origin.east T P _ (by omega)).symm)
    (fun i hi => by simpa using ce i hi) ok
  simpa only [Nat.zero_add] using out

/-- Direct reconstruction from an H-bit center word and the empty initial
eastern half. No future singleton center disagreement is an input. -/
theorem checked_root (T P H C E W : Nat)
    (driver : ∀ t<H, C.testBit t=Rule30Submission.Origin.word T P t)
    (east : eastOK C E H 0 0=true) (west : westOK W H 0 E C=true) :
    ∀ k<H, (Rule30Submission.Origin.root T P) (-(k:Int))=W.testBit k := by
  let x := Rule30Submission.Origin.root T P
  have ce (t : Nat) (ht : t<H) : C.testBit t=evol x t 0 :=
    (driver t ht).trans (Rule30Submission.Origin.exact_trace T P t).symm
  have ri := checked_east T P H C E driver east
  intro k hk
  have w := west_sound x W H 0 E C 0 ce (fun t ht => by simpa using ri t ht) west k hk
  simpa only [x,Nat.zero_add,Int.zero_sub] using w.symm

end Rule30Submission.Inverse
