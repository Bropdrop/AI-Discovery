import SevenEscape
import Ruliology.CellularAutomata.Rule30FiniteStrips
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

namespace Rule30Submission.WidthLift
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates
open SevenEscape (driver)

-- Each 256-bit set contains all admitted rows at its respective driver phase.
private def sets : Array Nat := #[
  0x400000404040000040004040400000400000000040400000400040405,
  0x4040004004000440404004000400044204400040000004004040040004000042,
  0x400040004040404040004000004040404000400000404040400040000040404,
  0x4400044044000440400004000400044004000440400004004000040004000440,
  0x400040004000404040004000400040404000400000004040400040004000404,
  0x800088008000880000008000800088008000880000008000000080008000880,
  0x100010001000100010001000100010001000100000001000100010001000100,
  0x2000200020002000000020002000200020002000000020000000200020002000,
  0x10001000100000000000100010001000100010000000100000001000100010,
  0x4040400000004000404000000040400040004000004000004040000000404000,
  0x4000000040004000400040004000400040000000400040004000400040004,
  0x4040004040000040404000004000004000400040400000004000000040000040]

private def allowed (p r : Nat) := (sets[p]?.getD 0).testBit r

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem cert : ∀ (p : Fin 12) (r : Fin 256), allowed p.val r.val = true →
    (driver p.val || r.val.testBit 0) = driver p.val ∧
    ∀ z : Bool, allowed ((p.val+1)%12) (stripStep 8 (driver p.val) z r.val)=true := by decide

/-- Every unknown eastern input is permitted at every tick. Eight white
    starting cells force the mask to equal this twelve-phase driver from
    time zero. -/
theorem eight_white (r : Nat→Nat) (east : Nat→Bool) (start : r 0=0)
    (step : ∀ t, r (t+1)=stripStep 8 (driver t) (east t) (r t)) (t : Nat) :
    (driver t || (r t).testBit 0)=driver t := by
  have driverMod (n : Nat) : driver (n%12)=driver n := by simp [driver]
  have reachable : ∀ n, r n<256 ∧ allowed (n%12) (r n)=true := by
    intro n
    induction n with
    | zero => rw [start]; decide
    | succ n ih =>
      have c:=(cert ⟨n%12,Nat.mod_lt _ (by decide)⟩ ⟨r n,ih.1⟩ ih.2).2 (east n)
      change allowed ((n%12+1)%12) (stripStep 8 (driver (n%12)) (east n) (r n))=true at c
      rw [driverMod,show (n%12+1)%12=(n+1)%12 by omega] at c
      rw [step]
      exact ⟨stripStep_lt ..,c⟩
  obtain ⟨small,ok⟩:=reachable t
  simpa only [driverMod] using
    (cert ⟨t%12,Nat.mod_lt _ (by decide)⟩ ⟨r t,small⟩ ok).1

/-- At any age and site of a row with a leftmost black cell, eight white
    neighbors to its east exclude this precise periodic future. -/
theorem excludes (x : Int→Bool) (lo i : Int) (A : Nat)
    (on : x lo=true) (off : ∀ p<lo,x p=false)
    (white : ∀ k<8,evol x A (i+1+(k:Nat))=false) :
    ¬ ∀ t,evol x (A+t) i=driver t := by
  intro drive
  let east (t : Nat) := evol x (A+t) (i+1+8)
  let r : Nat→Nat := Nat.rec 0 (fun t row=>stripStep 8 (driver t) (east t) row)
  have enc (t : Nat) : Rule30FiniteStrips.Enc x 8 (A+t) i (r t) := by
    induction t with
    | zero =>
      refine ⟨by change 0<2^8; decide,?_⟩
      intro k hk
      change (0:Nat).testBit k=evol x (A+0) (i+1+k)
      rw [Nat.add_zero,white k hk]; simp
    | succ t ih =>
      have e:=Rule30FiniteStrips.enc_step ih
      rw [drive] at e
      exact e
  have maskAt (t : Nat) : Rule30FiniteMaskedJen.orCol x i (A+t)=driver t := by
    have bit:=(enc t).2 0 (by decide)
    change (r t).testBit 0=evol x (A+t) (i+1+0) at bit
    rw [Int.add_zero] at bit
    unfold Rule30FiniteMaskedJen.orCol
    rw [drive,←bit]
    exact eight_white r east rfl (fun _=>rfl) t
  have periodic (t : Nat) : driver (t+12)=driver t := by simp [driver]
  apply Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic on off i
      ⟨A,12,by decide,?_⟩ ⟨A,12,by decide,?_⟩
  · intro n after
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le after
    change evol x (A+s+12) i=evol x (A+s) i
    rw [Nat.add_assoc,drive,drive,periodic]
  · intro n after
    obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le after
    rw [Nat.add_assoc,maskAt,maskAt,periodic]

/-- No choice of the exterior bits can lift either recorded 84-tick walk to
    eight cells. Only cells 7 and 8 in three consecutive rows are needed. -/
theorem no_lift (b : Bool) (v : Nat→Nat→Bool)
    (dynamics : ∀ t j, j<8 → v (t+1) (j+1)=rule (v t j) (v t (j+1)) (v t (j+2))) :
    ¬ ∀ t, t≤84 → ∀ k, k<7 → v t (k+1)=(SevenEscape.loop b t).2.testBit k := by
  intro agrees
  have fragment : ∀ f : Bool, (SevenEscape.loop f 3).2=54 ∧
      (SevenEscape.loop f 4).2=18 ∧ (SevenEscape.loop f 5).2=63 := by decide
  obtain ⟨three,four,five⟩:=fragment b
  have a:=agrees 3 (by decide) 5 (by decide)
  have b₁:=agrees 3 (by decide) 6 (by decide)
  have c:=agrees 4 (by decide) 5 (by decide)
  have d:=agrees 4 (by decide) 6 (by decide)
  have e:=agrees 5 (by decide) 6 (by decide)
  rw [three] at a b₁
  rw [four] at c d
  rw [five] at e
  change v 3 6=true at a
  change v 3 7=false at b₁
  change v 4 6=false at c
  change v 4 7=false at d
  change v 5 7=false at e
  have x:=dynamics 3 6 (by decide)
  have y:=dynamics 4 6 (by decide)
  have z:=dynamics 3 7 (by decide)
  change v 4 7=rule (v 3 6) (v 3 7) (v 3 8) at x
  change v 5 7=rule (v 4 6) (v 4 7) (v 4 8) at y
  change v 4 8=rule (v 3 7) (v 3 8) (v 3 9) at z
  rw [a,b₁,d] at x
  rw [c,d,e] at y
  rw [b₁] at z
  cases h : v 3 8 <;> simp [rule,h] at x z
  simp [rule,z] at y

end Rule30Submission.WidthLift
