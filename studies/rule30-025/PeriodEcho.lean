import R019
import Mathlib.GroupTheory.OrderOfElement

namespace Rule30Submission.PeriodEcho

abbrev Word (P : Nat) := Fin P → Bool

def plus {P : Nat} (a b : Word P) : Word P := fun i => xor (a i) (b i)

-- X+1 on phase words. The modulo indexing can be taken at any positive period.
def adjacent (P : Nat) (f : Word P) : Word P := fun i =>
  xor (f i) (f ⟨(i.val+1)%P,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def transfer (P : Nat) : Equiv.Perm (Word P × Word P) where
  toFun v := (v.2,plus (adjacent P v.2) v.1)
  invFun v := (plus (adjacent P v.1) v.2,v.1)
  left_inv v := by
    rcases v with ⟨a,b⟩
    apply Prod.ext
    · funext i; change xor _ (xor _ _) = _; simp
    · rfl
  right_inv v := by
    rcases v with ⟨a,b⟩
    apply Prod.ext
    · rfl
    · funext i; change xor _ (xor _ _) = _; simp

def state (P : Nat) (f : Word P) : Nat → Word P × Word P
  | 0 => (fun _ => false, adjacent P f)
  | n+1 => transfer P (state P f n)

def C (P n : Nat) (f : Word P) : Word P := (state P f n).1

theorem recurrence (P n : Nat) (f : Word P) :
    C P (n+2) f = plus (adjacent P (C P (n+1) f)) (C P n f) := rfl

private theorem power_state (P n : Nat) (f : Word P) :
    state P f n = (transfer P ^ n) (state P f 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change transfer P (state P f n) = _
    rw [ih,pow_succ']; rfl

theorem common_echo (P w M : Nat) (hw : 0<w) :
    ∃ d, M<d ∧ w∣d ∧ ∀ f : Word P, C P d f=(fun _ => false) := by
  classical
  let σ := transfer P
  let h := orderOf σ
  have hpos : 0<h := orderOf_pos σ
  let k := w*(M+1)
  let d := h*k
  refine ⟨d,?_,?_,?_⟩
  · have a := Nat.mul_le_mul_right (M+1) hw
    have b := Nat.mul_le_mul_right k hpos
    dsimp [d,k] at *
    omega
  · exact ⟨h*(M+1),by dsimp [d,k]; ring⟩
  · intro f
    have perm : σ^d = 1 := by
      dsimp [d,k,h]; rw [pow_mul,pow_orderOf_eq_one,one_pow]
    rw [C,power_state]
    change ((σ^d) (state P f 0)).1=_
    rw [perm]; rfl

-- Expand the characteristic-two polynomial on an ordinary time sequence.
def echo : Nat → (Nat → Bool) → Nat → Bool
  | 0, _, _ => false
  | 1, f, t => xor (f (t+1)) (f t)
  | n+2, f, t => xor (xor (echo (n+1) f (t+1)) (echo (n+1) f t)) (echo n f t)

private theorem phase_match (P : Nat) (hp : 0<P) (f : Nat→Bool) (T : Nat)
    (per : ∀ t≥T,f (t+P)=f t) (n j : Nat) :
    echo n f (T+j) =
    C P n (fun i => f (T+i.val)) ⟨j%P,Nat.mod_lt _ hp⟩ := by
  have shift (j : Nat) : f (T+j)=f (T+j%P) := by
    have e (k : Nat) : f (T+j%P+k*P)=f (T+j%P) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per _ (by omega),ih]
    have z := e (j/P)
    rwa [Nat.add_assoc,Nat.mul_comm (j/P) P,Nat.mod_add_div] at z
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        change xor (f (T+j+1)) (f (T+j)) =
          xor (f (T+j%P)) (f (T+(j%P+1)%P))
        rw [Nat.add_assoc,shift (j+1),shift j,Nat.mod_add_mod]
        exact Bool.xor_comm _ _
      | succ n =>
        rw [echo,recurrence]
        simp only [plus,adjacent,show T+j+1=T+(j+1) by omega,
          ih (n+1) (by omega) (j+1),ih (n+1) (by omega) j,ih n (by omega) j,Nat.mod_add_mod]
        rw [Bool.xor_comm (C _ _ _ _) (C _ _ _ _)]

-- A single progression of widths annihilates *every* phase word of the proposed period.
theorem tail_multiples (P : Nat) (hp : 0<P) :
    ∃ K, 0<K ∧ 256∣K ∧ ∀ d, K∣d → ∀ (f : Nat→Bool) (T : Nat),
    (∀ t≥T,f (t+P)=f t) → ∀ t≥T, echo d f t=false := by
  classical
  let h := orderOf (transfer P)
  refine ⟨256*h,Nat.mul_pos (by decide) (orderOf_pos _),dvd_mul_right _ _,?_⟩
  intro d div f T per t ht
  obtain ⟨m,rfl⟩ := div
  obtain ⟨j,rfl⟩ : ∃ j,t=T+j := ⟨t-T,by omega⟩
  have e : transfer P ^ (256*h*m) = 1 := by
    rw [show 256*h*m=h*(256*m) by ring,pow_mul]
    simp [h,pow_orderOf_eq_one]
  rw [phase_match P hp f T per,C,power_state,e]
  rfl

theorem tail_echo (P w M : Nat) (hp : 0<P) (hw : 0<w) :
    ∃ d, M<d ∧ w∣d ∧ ∀ (f : Nat→Bool) (T : Nat),
    (∀ t≥T,f (t+P)=f t) → ∀ t≥T, echo d f t=false := by
  obtain ⟨d,late_,dvd,all_zero⟩ := common_echo P w M hw
  refine ⟨d,late_,dvd,fun f T per t h => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, t=T+j := ⟨t-T,by omega⟩
  rw [phase_match P hp f T per,all_zero]

end Rule30Submission.PeriodEcho
