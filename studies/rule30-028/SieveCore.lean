import Sieve
import Superpose
import Order
import Translated

namespace Rule30Submission.SieveCore
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Sieve
open Rule30Submission.BondErase Rule30Submission.MovingEval

private def digit (n s : Nat) : Digit :=
  if n%2=0 then (if s%2=0 then .ee else .eo)
  else (if s%2=0 then .oe else .oo)

private theorem reconstruct (n s : Nat) : child (digit n s) (n/2,s/2)=(n,s) := by
  unfold digit
  split <;> split <;> simp only [child,Prod.mk.injEq] <;> omega

/-- Compute the weight bits of a fine cell recursively from its unique ancestor.
The same four states and transition table work at every depth and every width. -/
noncomputable def descend : Nat → Nat → Nat → State
  | 0,n,s => state (n,s)
  | r+1,n,s => step (digit n s) (descend r (n/2) (s/2))

theorem exact (r n s : Nat) : descend r n s=state (n,s) := by
  induction r generalizing n s with
  | zero => rfl
  | succ r ih => rw [descend,ih,←refine,reconstruct]

noncomputable def prune (r d : Nat) (q : Nat → Field) (s : Nat) (y : Int) :=
  if (descend r (d-y.natAbs) s).1=1 then q s y else false

theorem same_response (r d : Nat) (q : Nat → Field) :
    response (prune r d q) d 0 0=response q d 0 0 := by
  apply Superpose.sparse_causal
  intro s y e w hit
  simp only [Nat.zero_add] at *
  have h:=impulse d 0 s y (by omega)
  simp only [Nat.zero_add,hit,bit,ite_true] at h
  simp only [prune,exact,h.symm,ite_true]

-- The complete first q ages have already been removed. Inside the later ages
-- remove the translated second cone, then use the binary recursion on everything left.
noncomputable def remaining (r m A : Nat) :=
  let d:=2^r*(3*m)
  prune r d (Translated.trim r 1 0 (actual_tail A (2^r)))

theorem actual_core (r m A : Nat) :
    let d:=2^r*(3*m)
    response (Interior.core A) d A 0 = response (remaining r m A) d 0 0 := by
  dsimp only
  let d:=2^r*(3*m)
  have mult : 3*2^r∣d := ⟨m,by dsimp [d]; ring⟩
  have h:=core_tail A (2^r) r d le_rfl mult
  have erased := Translated.erase r (3*m) 1 0 (actual_tail A (2^r)) (Translated.second_block m)
  exact h.trans (erased.symm.trans (same_response r d _).symm)

/-- Put the full power of two in the tile size. This makes the stopping
    test on the third translated cone sharp on a cofinal qualifying progression. -/
theorem ordered_widths (P : Nat) (hp : 0<P) :
    ∃ v m : Nat, Odd m ∧ 256∣(2^v*m) ∧ ∀ r : Nat,
      let k:=v+r
      let d : Nat:=2^k*(3*m)
      let A : Nat:=18+d
      2^r≤d ∧ cell A (-(d:Int))=true ∧ cell A (d:Int)=false ∧
      response (Interior.core A) d A 0=response (remaining k m A) d 0 0 ∧
      (¬∀ f, Translated.Cone f (2^k) 2 0 → response f d 0 0=false) ∧
      ∀ T, T≤A → (∀ t≥T, cell (t+P) 0=cell t 0) →
        response (remaining k m A) d 0 0=Joined.seam (d-2) A := by
  obtain ⟨K,pos,mult,need⟩:=Qualified.required_core P hp
  obtain ⟨v,m,odd,fac⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : K≠0)
  refine ⟨v,m,odd,fac ▸ mult,?_⟩
  intro r
  dsimp only
  let d : Nat:=2^(v+r)*(3*m)
  have form : d=2^r*(3*K) := by dsimp [d]; rw [fac,pow_add]; ring
  have step : K∣d := ⟨3*2^r,by rw [form]; ring⟩
  have phase:=dvd_trans mult step
  have grow : 2^r≤d := by rw [form]; exact Nat.le_mul_of_pos_right _ (by omega)
  have wide : 256≤d := Nat.le_of_dvd ((Nat.two_pow_pos r).trans_le grow) phase
  have ⟨w,e⟩:=Order.ordered d wide phase
  have third_ : ¬∀ f, Translated.Cone f (2^(v+r)) 2 0 → response f d 0 0=false := by
    intro erase
    have quiet := (Translated.universal_iff (v+r) (3*m) 2 0).mp erase
    obtain ⟨j,odd_eq⟩:=odd
    rw [Translated.third_block m (by omega)] at quiet
    contradiction
  exact ⟨grow,w,e,actual_core (v+r) m _,third_,fun T late_ per =>
    (actual_core (v+r) m _).symm.trans (need d wide step T late_ per)⟩

-- The last possible center bond always has coefficient one. Recursion cannot
-- delete this site by a zero weight, irrespective of the number of subdivisions.
theorem surviving_tip (r n : Nat) : (descend r (n+1) n).1=1 := by
  rw [exact,last_weight]

end Rule30Submission.SieveCore
