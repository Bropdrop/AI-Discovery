import Std

/-!
Digit recursion with the units digit read first. A word's final zeros are the
leading zeros of the usual written representation. State outputs distinguish
the possible normalizations of a homogeneous series system.
-/

namespace GovernedDiscovery.DigitAutomaton

def zeroDigit {d : Nat} (hd : 1 < d) : Fin d := ⟨0,by omega⟩

def Compatible {d : Nat} (hd : 1 < d) (step : Q → Fin d → Q) (out : Q → α) : Prop :=
  ∀ q, out (step q (zeroDigit hd)) = out q

def Branches {d : Nat} (step : Q → Fin d → Q) (b : Q → Nat → α) : Prop :=
  ∀ q n (r : Fin d), b q (d*n+r.val) = b (step q r) n

def Realizes {d : Nat} (step : Q → Fin d → Q) (out : Q → α) (b : Q → Nat → α) : Prop :=
  (∀ q, b q 0=out q) ∧ Branches step b

/-- Canonical radix evaluation. The empty digit word is used for zero. -/
def eval {d : Nat} (hd : 1 < d) (step : Q → Fin d → Q) (out : Q → α) (q : Q) (n : Nat) : α :=
  if h : n=0 then out q
  else eval hd step out (step q ⟨n%d,Nat.mod_lt _ (by omega)⟩) (n/d)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hd

theorem eval_zero {d : Nat} (hd : 1 < d) (step : Q → Fin d → Q) (out : Q → α) (q : Q) :
    eval hd step out q 0 = out q := by rw [eval]; simp

theorem eval_branch {d : Nat} (hd : 1 < d) {step : Q → Fin d → Q} {out : Q → α}
    (consistent : Compatible hd step out) : Branches step (eval hd step out) := by
  intro q n r
  by_cases zero : d*n+r.val=0
  · have nv : n=0 := by
      have : d*n=0 := by omega
      rcases (Nat.mul_eq_zero.mp this) with h|h <;> omega
    have rv : r=zeroDigit hd := Fin.ext (by simp only [zeroDigit]; omega)
    rw [zero,nv,rv,eval_zero,eval_zero,consistent]
  · rw [eval, dif_neg zero]
    have div : (d*n+r.val)/d=n := by
      rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt r.isLt,Nat.add_zero]
    have rem : (⟨(d*n+r.val)%d,Nat.mod_lt _ (by omega)⟩ : Fin d)=r := by
      apply Fin.ext
      exact (Nat.mul_add_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt r.isLt)
    rw [div,rem]

theorem must_be_compatible {d : Nat} (hd : 1 < d) {step : Q → Fin d → Q} {out : Q → α}
    {b : Q → Nat → α} (h : Realizes step out b) : Compatible hd step out := by
  intro q
  have atZero := h.2 q 0 (zeroDigit hd)
  simpa [zeroDigit,h.1] using atZero.symm

/-- The solution with prescribed constants is unique. -/
theorem eq_eval {d : Nat} (hd : 1 < d) {step : Q → Fin d → Q} {out : Q → α}
    {b : Q → Nat → α} (h : Realizes step out b) : b=eval hd step out := by
  funext q n
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    by_cases z : n=0
    · subst n; rw [eval_zero,h.1]
    · let r : Fin d := ⟨n%d,Nat.mod_lt _ (by omega)⟩
      have br := h.2 q (n/d) r
      have split : d*(n/d)+r.val=n := Nat.div_add_mod n d
      rw [split] at br
      rw [br,eval,dif_neg z]
      exact ih (n/d) (Nat.div_lt_self (by omega) hd) (step q r)

theorem solution_exists_iff {d : Nat} (hd : 1 < d) (step : Q → Fin d → Q) (out : Q → α) :
    (∃ b, Realizes step out b) ↔ Compatible hd step out := by
  constructor
  · rintro ⟨b,h⟩; exact must_be_compatible hd h
  · intro h; exact ⟨eval hd step out,eval_zero hd step out,eval_branch hd h⟩

theorem is_solution_iff {d : Nat} (hd : 1 < d) (step : Q → Fin d → Q) (out : Q → α)
    (b : Q → Nat → α) : Realizes step out b ↔ Compatible hd step out ∧ b=eval hd step out := by
  constructor
  · intro h; exact ⟨must_be_compatible hd h,eq_eval hd h⟩
  · rintro ⟨h,rfl⟩; exact ⟨eval_zero hd step out,eval_branch hd h⟩

def run {d : Nat} (step : Q → Fin d → Q) (q : Q) (w : List (Fin d)) := w.foldl step q

def wordValue {d : Nat} : List (Fin d) → Nat
  | [] => 0
  | r::w => d*wordValue w+r.val

/-- The state machine accepts exactly the prescribed digit language, including any
number of padding zeros on the most significant end of a word. -/
theorem eval_word {d : Nat} (hd : 1 < d) {step : Q → Fin d → Q} {out : Q → α}
    (h : Compatible hd step out) (q : Q) (w : List (Fin d)) :
    eval hd step out q (wordValue w) = out (run step q w) := by
  induction w generalizing q with
  | nil => exact eval_zero hd step out q
  | cons r w ih => exact (eval_branch hd h q _ r).trans (ih _)

def digitSection {d : Nat} (a : Nat → α) (r : Fin d) (n : Nat) := a (d*n+r.val)

def residual {d : Nat} (a : Nat → α) : List (Fin d) → Nat → α
  | [] => a
  | r::w => residual (digitSection a r) w

theorem residual_append {d : Nat} (a : Nat → α) (v w : List (Fin d)) :
    residual a (v++w) = residual (residual a v) w := by
  induction v generalizing a with
  | nil => rfl
  | cons r v ih => exact ih (digitSection a r)

theorem residual_formula {d : Nat} (a : Nat → α) (w : List (Fin d)) (n : Nat) :
    residual a w n = a (d^w.length*n + wordValue w) := by
  induction w generalizing a with
  | nil => simp [residual,wordValue]
  | cons r w ih =>
    simp only [residual,ih,digitSection,List.length_cons,Nat.pow_succ',wordValue]
    congr 1
    grind

theorem residual_state {d : Nat} {step : Q → Fin d → Q} {b : Q → Nat → α}
    (hb : Branches step b) (q : Q) (w : List (Fin d)) : residual (b q) w=b (run step q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons r w ih =>
    change residual (digitSection (b q) r) w = b (run step (step q r) w)
    have s : digitSection (b q) r=b (step q r) := funext fun n => hb q n r
    rw [s,ih]

#print axioms is_solution_iff
#print axioms eval_word
#print axioms residual_formula
#print axioms residual_state

end GovernedDiscovery.DigitAutomaton
