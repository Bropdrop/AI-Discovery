import R030

namespace Rule30Submission.Synthesis
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30Submission SourceMemory Scale PeriodEcho

/-- Temporal difference on the official singleton evolution. -/
def discrepancy (P t : Nat) (x : Int) := xor (cell (t+P) x) (cell t x)

/-- Full Boolean derivative, including the quadratic difference term. -/
theorem difference (P t : Nat) (x : Int) :
    discrepancy P (t+1) x = xor (discrepancy P t (x-1))
      (xor ((!cell t (x+1)) && discrepancy P t x)
        (xor ((!cell t x) && discrepancy P t (x+1))
          (discrepancy P t x && discrepancy P t (x+1)))) := by
  unfold discrepancy
  rw [show t+1+P=t+P+1 by omega]
  simp only [cell]
  exact (by decide : ∀ a b c l m r : Bool,
    xor (rule l m r) (rule a b c) = xor (xor l a)
      (xor ((!c) && xor m b) (xor ((!b) && xor r c) (xor m b && xor r c)))) _ _ _ _ _ _

private theorem xor_zero (a b : Bool) : xor a b=false ↔ a=b := by decide +revert

theorem silent_step (P t : Nat) (x : Int) (now : discrepancy P t x=false)
    (later : discrepancy P (t+1) x=false) :
    discrepancy P t (x-1)=(!cell t x && discrepancy P t (x+1)) := by
  rw [difference,now] at later
  simpa only [Bool.and_false,Bool.false_and,Bool.xor_false,Bool.false_xor,
    xor_zero] using later

def westernField (A t : Nat) (x : Int) :=
  if x = -1 then response Q 2 (A+2*t) (-2) else false

def otherField (A t : Nat) (x : Int) :=
  if x = -1 then false else NestTransfer.effective Q A 0 t x

def west (D A : Nat) := response (westernField A) D 0 0

/-- All remaining sources and both initial endpoints. -/
def remainder (D A : Nat) :=
  xor (Diamond.ends (2*D) A 0) (response (otherField A) D 0 0)

private theorem fields (A : Nat) : NestTransfer.effective Q A 0 =
    fun t => add (westernField A t) (otherField A t) := by
  funext t x
  by_cases h : x = -1
  · subst x
    simp [add,westernField,otherField,NestTransfer.effective]
  · simp [add,westernField,otherField,h]

/-- Physical separation of one complete western coarse column with the
    matching two-tick phase and both causal endpoints. -/
theorem split (D A : Nat) :
    echo (2*D) (fun t=>cell t 0) A=xor (west D A) (remainder D A) := by
  rw [Diamond.telescope,←Scale.specialize]
  have tr:=NestTransfer.transfer Q A 0 D 0 0
  simp only [Nat.mul_zero,Nat.add_zero,Int.mul_zero,Int.add_zero] at tr
  rw [tr,fields,Region.linear]
  unfold west remainder
  exact (by decide : ∀ a b c : Bool,xor a (xor b c)=xor b (xor a c)) _ _ _

/-- The whole remainder must match the western channel at every late starting
    age, simultaneously for all widths of this period-annihilating progression. -/
theorem required_match (P : Nat) (pos : 0<P) :
    ∃ K, 0<K ∧ 256∣K ∧ ∀ D, K∣2*D → ∀ T,
      (∀ t≥T,cell (t+P) 0=cell t 0) → ∀ A≥T, west D A=remainder D A := by
  obtain ⟨K,h,div,kill⟩:=tail_multiples P pos
  refine ⟨K,h,div,?_⟩
  intro D ok T per A late
  have eqn:=kill (2*D) ok (fun t=>cell t 0) T per A late
  simpa only [split,xor_zero] using eqn

end Rule30Submission.Synthesis
