import R036
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.Cut
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

/-- Only a white-to-black bond can change the east contribution relative to
    closing the strip against a white exterior. -/
def incoming (t w : Nat) : Bool := !cell t (w : Int) && cell t ((w : Int)+1)

private theorem row_step (A B w : Nat)
    (same : ∀ j : Nat, j ≤ w → cell A (j : Int) = cell B (j : Int))
    (gate : incoming A w = incoming B w) :
    ∀ j : Nat, 0 < j → j ≤ w → cell (A+1) (j : Int) = cell (B+1) (j : Int) := by
  intro j pos room
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  change rule (cell A (((i+1:Nat):Int)-1)) (cell A ((i+1:Nat):Int)) (cell A (((i+1:Nat):Int)+1)) =
    rule (cell B (((i+1:Nat):Int)-1)) (cell B ((i+1:Nat):Int)) (cell B (((i+1:Nat):Int)+1))
  rw [show ((i+1:Nat):Int)-1=(i:Int) by omega,same i (by omega),same (i+1) room]
  by_cases strict : i+1 < w
  · rw [show (((i+1:Nat):Int)+1)=((i+2:Nat):Int) by omega,same (i+2) (by omega)]
  · have edge : i+1=w := by omega
    subst w
    unfold incoming at gate
    rw [same (i+1) le_rfl] at gate
    generalize cell B ((i+1:Nat):Int) = mid at gate ⊢
    cases mid <;> simp_all [rule]

/-- If a periodic singleton center is assumed, every deterministic finite
    memory predictor for the physical incoming bond must err before a
    stated age. It may read the entire inner strip and the clock phase and
    update its memory from the actual current bond. -/
theorem prediction_deadline {S : Type} [Fintype S] (w N P : Nat)
    (width : 0<w) (positive : 0<P)
    (per : ∀ t, N≤t → cell (t+P) 0=cell t 0)
    (memory : Nat → S)
    (update : Nat → (Fin w → Bool) → S → Bool → S)
    (predict : Nat → (Fin w → Bool) → S → Bool)
    (updates : ∀ t, N≤t → memory (t+1)=update (t%P) (ReservoirBranch.prefix w t) (memory t) (incoming t w)) :
    ∃ t, N≤t ∧ t < 2*(N+(2^w*Fintype.card S)*P) ∧
      predict (t%P) (ReservoirBranch.prefix w t) (memory t) ≠ incoming t w := by
  classical
  let K := 2^w*Fintype.card S
  let age (i : Nat) := N+i*P
  let record (i : Fin (K+1)) := (ReservoirBranch.prefix w (age i.val), memory (age i.val))
  obtain ⟨i,j,distinct,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt record (by simp [K,Fintype.card_pi])
  wlog order : i < j generalizing i j
  · exact this j i distinct.symm eq.symm (by omega)
  let a:=age i.val
  let b:=age j.val
  have cap : b≤N+K*P := Nat.add_le_add_left (Nat.mul_le_mul_right P (Nat.le_of_lt_succ j.isLt)) N
  have earlier : a<b := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right order positive) N
  have na : N≤a := Nat.le_add_right ..
  have phase (s : Nat) : (a+s)%P=(b+s)%P := by
    dsimp [a,b,age]; simp [show ∀ k : Nat, N+k*P+s=N+s+k*P by intro k; omega]
  have center (s : Nat) : cell (a+s) 0=cell (b+s) 0 := by
    have clock (k : Nat) : cell (age k+s) 0=cell (N+s) 0 := by
      dsimp [age]; rw [show N+k*P+s=N+s+k*P by omega]
      exact periodic_mul (T:=N) (P:=P) (f:=fun t=>cell t 0) per k (N+s) (by omega)
    exact (clock i.val).trans (clock j.val).symm
  by_contra! good
  have induction_ (s : Nat) (room : s≤b) :
      ReservoirBranch.prefix w (a+s)=ReservoirBranch.prefix w (b+s) ∧ memory (a+s)=memory (b+s) := by
    induction s with
    | zero => exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    | succ s ih =>
      obtain ⟨row,mem⟩ := ih (by omega)
      have pa:=good (a+s) (by omega) (by change a+s<2*(N+K*P); omega)
      have pb:=good (b+s) (by omega) (by change b+s<2*(N+K*P); omega)
      have flux : incoming (a+s) w=incoming (b+s) w := by rw [←pa,←pb,phase,row,mem]
      constructor
      · funext v
        apply row_step (a+s) (b+s) w _ flux (v.val+1) (by omega) (by omega)
        intro j hj
        cases j with
        | zero => simpa using center s
        | succ j => exact congrFun row ⟨j,by omega⟩
      · rw [show a+(s+1)=a+s+1 by omega,show b+(s+1)=b+s+1 by omega,updates _ (by omega),updates (b+s) (by omega),phase,row,mem,flux]
  apply window_jen earlier (fun s _=>center s)
  intro s hs
  have first:=congrFun (induction_ s hs.le).1 ⟨0,width⟩
  unfold orCol
  rw [center]
  exact congrArg (fun z=>cell (b+s) 0 || z) first

end Rule30Submission.Cut
