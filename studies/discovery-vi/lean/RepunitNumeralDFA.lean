import PointedCoefficients
import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Fintype.Option

/-! The concrete finite digit automaton for positive base-p^e repunits,
read least-significant digit first in base p. Redundant high zeros are allowed. -/
namespace GovernedDiscovery.RepunitNumeralDFA
open GeneralizedParity

inductive Phase (r : ℕ)
  | start | gap (remaining : Fin (r+1)) | done | dead
deriving DecidableEq

private def encode {r} : Phase r → Option (Option (Option (Fin (r+1))))
  | .start => none
  | .done => some none
  | .dead => some (some none)
  | .gap j => some (some (some j))

private def decode {r} : Option (Option (Option (Fin (r+1)))) → Phase r
  | none => .start
  | some none => .done
  | some (some none) => .dead
  | some (some (some j)) => .gap j

private def equivalence (r : ℕ) : Phase r ≃ Option (Option (Option (Fin (r+1)))) :=
  ⟨encode,decode,fun s => by cases s <;> rfl,
    fun x => by rcases x with (_|(_|(_|x))) <;> rfl⟩

instance (r : ℕ) : Fintype (Phase r) := Fintype.ofEquiv _ (equivalence r).symm

/-- The number of states is the spacing exponent plus three. -/
theorem card_phase (r : ℕ) : Fintype.card (Phase r)=(r+1)+3 := by
  rw [Fintype.card_congr (equivalence r)]
  simp

def step (p r : ℕ) : Phase r → Fin p → Phase r
  | .start, a => if a.val=1 then .gap (Fin.last r) else .dead
  | .done, a => if a.val=0 then .done else .dead
  | .dead, _ => .dead
  | .gap j, a =>
    if h : j.val=0 then
      if a.val=1 then .gap (Fin.last r) else if a.val=0 then .done else .dead
    else if a.val=0 then .gap ⟨j.val-1, by have := j.isLt; omega⟩ else .dead

def accepting {r} : Phase r → Bool
  | .gap _ | .done => true
  | _ => false

def automaton (p r : ℕ) : DFA (Fin p) (Phase r) :=
  ⟨step p r,.start,{s | accepting s = true}⟩

instance (p r : ℕ) : DecidablePred (· ∈ (automaton p r).accept) :=
  fun s => inferInstanceAs (Decidable (accepting s=true))

/-- State semantics on a remaining numerical quotient. The distinguished
start state requires a positive repunit; gaps also allow zero remaining. -/
private def sem (p r : ℕ) : Phase r → ℕ → Prop
  | .start, n => ∃ k, n=repunitIndex (p^(r+1)) (k+1)
  | .gap j, n => ∃ k, n=p^j.val*repunitIndex (p^(r+1)) k
  | .done, n => n=0
  | .dead, _ => False

private theorem digit_uniq {p a b u v : ℕ} (hp : 0<p) (ha : a<p) (hb : b<p) :
    a+p*u=b+p*v ↔ a=b ∧ u=v := by
  constructor
  · intro e
    have h := congrArg (· % p) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
    subst b
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel e)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem start_digit (p r n : ℕ) (hp : 1<p) (a : Fin p) :
    sem p r .start (a.val+p*n) ↔ a.val=1 ∧ sem p r (.gap (Fin.last r)) n := by
  have expr (k : ℕ) : repunitIndex (p^(r+1)) (k+1) =
      1+p*(p^r*repunitIndex (p^(r+1)) k) := by
    rw [repunitIndex,pow_succ' p r,Nat.mul_assoc,Nat.add_comm]
  constructor
  · rintro ⟨k,e⟩
    rw [expr,digit_uniq (by omega) a.isLt hp] at e
    exact ⟨e.1,k,e.2⟩
  · rintro ⟨ha,k,eq⟩
    exact ⟨k,(digit_uniq (by omega) a.isLt hp).mpr ⟨ha,eq⟩ |>.trans (expr k).symm⟩

private theorem digit_zero (p n : ℕ) (hp : 1<p) (a : Fin p) :
    a.val+p*n=0 ↔ a.val=0 ∧ n=0 := by
  simpa only [Nat.mul_zero,Nat.zero_add] using
    (digit_uniq (by omega) a.isLt (by omega : 0<p) (u:=n) (v:=0))

private theorem gap_digit (p r n : ℕ) (hp : 1<p) (a : Fin p) (j : Fin (r+1)) (hj : j.val≠0) :
    sem p r (.gap j) (a.val+p*n) ↔ a.val=0 ∧ sem p r (.gap ⟨j.val-1,by have := j.isLt; omega⟩) n := by
  have e : p^j.val=p*p^(j.val-1) := by
    conv_lhs => rw [show j.val=(j.val-1)+1 by omega,pow_succ']
  have identity (k : ℕ) : p^j.val*repunitIndex (p^(r+1)) k =
      0+p*(p^(j.val-1)*repunitIndex (p^(r+1)) k) := by rw [e,Nat.mul_assoc,Nat.zero_add]
  constructor
  · rintro ⟨k,h⟩
    rw [identity,digit_uniq (by omega) a.isLt (by omega)] at h
    exact ⟨h.1,k,h.2⟩
  · rintro ⟨ha,k,h⟩
    exact ⟨k,((digit_uniq (by omega) a.isLt (by omega)).mpr ⟨ha,h⟩).trans (identity k).symm⟩

private theorem gap_zero (p r n : ℕ) (j : Fin (r+1)) (hj : j.val=0) :
    sem p r (.gap j) n ↔ n=0 ∨ sem p r .start n := by
  change (∃ k, n=p^j.val*repunitIndex _ k) ↔ _
  simp only [hj,pow_zero,one_mul]
  constructor
  · rintro ⟨_ | k,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨k,e⟩
  · rintro (rfl|⟨k,e⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨k+1,e⟩

private theorem step_correct (p r n : ℕ) (hp : 1<p) (s : Phase r) (a : Fin p) :
    sem p r (step p r s a) n ↔ sem p r s (a.val+p*n) := by
  cases s with
  | start =>
    rw [start_digit p r n hp a]
    by_cases h : a.val=1 <;> simp [step,h,sem]
  | dead => rfl
  | done =>
    change _ ↔ a.val+p*n=0
    rw [digit_zero p n hp a]
    by_cases h : a.val=0 <;> simp [step,h,sem]
  | gap j =>
    by_cases jz : j.val=0
    · rw [gap_zero p r _ j jz,start_digit p r n hp a,digit_zero p n hp a]
      by_cases h : a.val=1
      · simp [step,jz,h]
      · by_cases hz : a.val=0 <;> simp [step,jz,h,hz,sem]
    · rw [gap_digit p r n hp a j jz]
      by_cases hz : a.val=0 <;> simp [step,jz,hz,sem]

private theorem empty_correct (p r : ℕ) (s : Phase r) : accepting s=true ↔ sem p r s 0 := by
  cases s with
  | gap j => exact ⟨fun _ => ⟨0,by simp [repunitIndex]⟩,fun _ => rfl⟩
  | start => simp [accepting,sem,repunitIndex]
  | done => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | dead => simp [accepting,sem]

/-- Reading any finite little-endian word accepts exactly when its numerical
value is a positive repunit in the base p^(r+1). -/
theorem accepts_iff (p r : ℕ) (hp : 1<p) (w : List (Fin p)) :
    w ∈ (automaton p r).accepts ↔ ∃ k, Nat.ofDigits p (w.map Fin.val)=repunitIndex (p^(r+1)) (k+1) := by
  have hw (s : Phase r) (v : List (Fin p)) :
      accepting ((automaton p r).evalFrom s v)=true ↔ sem p r s (Nat.ofDigits p (v.map Fin.val)) := by
    induction v generalizing s with
    | nil => exact empty_correct p r s
    | cons a t ih => exact (ih _).trans (step_correct p r _ hp s a)
  exact hw .start w

#print axioms card_phase
#print axioms accepts_iff
end GovernedDiscovery.RepunitNumeralDFA
