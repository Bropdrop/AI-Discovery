import Qualified
import JointSeam
import BondErase

namespace Rule30Submission.BoundarySchism
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.BondErase Rule30Submission.Flux Rule30Submission.JointSeam

-- Both reductions hold at the same width, for a fixed base chosen before
-- either the exponent or the transient. The surviving inputs are actual bonds.
theorem retained_tail (P : Nat) (hp : 0<P) :
    ∃ K, 0<K ∧ 256∣K ∧ ∀ r T,
      let d := 2^r*(3*K)
      let A := 18+d
      T≤A → (∀ t≥T, cell (t+P) 0=cell t 0) →
        BondErase.read (actual_tail A (2^r)) d 0 =
          xor (first (2^r) (3*K) (difference (A-1)) A)
            (xor (second (2^r) (3*K) (difference A) A)
              (taps r 1 (first (2^r) (3*K) (difference A)) A)) := by
  obtain ⟨K,hK,align,necessary⟩ := Qualified.required_core P hp
  refine ⟨K,hK,align,?_⟩
  intro r T
  dsimp only
  intro late_ per
  let d:=2^r*(3*K)
  let A:=18+d
  have scale : 3*2^r∣d := ⟨K,by dsimp [d]; ring⟩
  have step : K∣d := ⟨3*2^r,by dsimp [d]; ring⟩
  have p : 0<d := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have wide : 256≤d := Nat.le_of_dvd p (dvd_trans align step)
  have eqn := necessary d wide step T late_ per
  exact ((core_tail A _ r d le_rfl scale).symm.trans eqn).trans (actual (3*K) r (by omega))

theorem unbounded_choice (K T L : Nat) (pos : 0<K) :
    ∃ r, L≤2^r ∧ T≤18+2^r*(3*K) := by
  let r:=max T L
  have high := Nat.lt_two_pow_self (n:=r)
  have grow : 2^r≤2^r*(3*K) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨r,by dsimp [r] at *; omega,by dsimp [r] at *; omega⟩

end Rule30Submission.BoundarySchism
