import R019

namespace Rule30Submission.EastFold
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory

def eastern (h t : Nat) : Bool := Q t ((t:Int)-h)

private theorem right_repeat (j t d : Nat) (dv : 2^j ∣ d) : R j (d+t)=R j t := by
  obtain ⟨m,rfl⟩ := dv
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2^j*m+2^j+t=(2^j*m+t)+2^j by omega,R_periodic,ih]

-- For the fixed eastern depth, the two genuine adjacent cells return independently.
theorem align (k s d : Nat) (dv : 2^(19+k) ∣ d) :
    eastern (19+k) (d+18+s)=eastern (19+k) (18+s) := by
  have fine : 2^(18+k)∣d := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 18+k≤19+k)) dv
  have word (a : Nat) : eastern (19+k) a = (R (19+k) a && R (18+k) a) := by
    simp only [eastern,Q,R,show (a:Int)-(19+k:Nat)+1=(a:Int)-(18+k:Nat) by omega]
  simp only [word,Nat.add_assoc,right_repeat _ _ _ dv,right_repeat _ _ _ fine]

-- After phase alignment the contributing source is a product at western depth ≤17.
theorem fold (k s d : Nat) (dv : 2^(19+k)∣d) :
    eastern (19+k) (d+18+s) =
      if k≤17+2*s then
        D (17+2*s-k) (18+s) && D (17+2*s-k+1) (18+s)
      else false := by
  rw [align k s d dv]
  by_cases e : k≤17+2*s
  · simp only [ite_eq_left e,eastern,Q,D]
    congr 2 <;> omega
  · rw [ite_eq_right e,eastern,Q,cell_eq_false_of_lt _ _ (by omega)]
    rfl

theorem active_window (k s d : Nat) (dv : 2^(19+k)∣d) (cap : 2*s≤k)
    (on : eastern (19+k) (d+18+s)=true) :
    k/2-8≤s ∧ s≤k/2 ∧ 17+2*s-k≤17 := by
  rw [fold _ _ _ dv] at on
  split at on <;> simp_all; omega

end Rule30Submission.EastFold
