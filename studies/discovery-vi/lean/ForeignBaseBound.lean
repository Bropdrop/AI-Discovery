import RepunitGapObstruction
import Mathlib.Computability.DFA

/-! Finite cutoff for every foreign-base automaton whose canonical input language
represents only d-repunits. The obstruction uses three accepted words. -/
namespace GovernedDiscovery.ForeignBase
open GeneralizedParity GovernedDiscovery.RepunitGap

def value (p : ℕ) : List (Fin p) → ℕ
  | [] => 0
  | a::w => a.val+p*value p w

theorem value_append (p : ℕ) (a b : List (Fin p)) :
    value p (a++b) = value p a + p^a.length * value p b := by
  induction a with
  | nil => simp [value]
  | cons h w ih =>
    simp only [List.cons_append,value,ih,List.length_cons,pow_succ]
    ring

theorem value_lt (p : ℕ) (w : List (Fin p)) : value p w < p^w.length := by
  induction w with
  | nil => simp [value]
  | cons a w ih =>
    rw [value,List.length_cons,pow_succ']
    have := Nat.mul_le_mul_left p (show value p w + 1 ≤ p^w.length by omega)
    rw [Nat.mul_add_one] at this
    have := a.isLt
    omega

/-- Canonical positive words have a nonzero most significant digit; this bound
is an arithmetic way to state that condition for the little-endian encoding. -/
def Canonical (p : ℕ) (w : List (Fin p)) : Prop :=
  w ≠ [] ∧ p^(w.length-1) ≤ value p w

private theorem shorter {p : ℕ} (hp : 1<p) {v w : List (Fin p)} (hw : Canonical p w)
    (h : v.length < w.length) : value p v < value p w :=
  lt_of_lt_of_le (value_lt p v) ((Nat.pow_le_pow_right (by omega) (show v.length ≤ w.length-1 by omega)).trans hw.2)

private theorem index_mono {d : ℕ} (hd : 1<d) : StrictMono (repunitIndex d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [repunitIndex_succ_add]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))

/-- Every accepted canonical word must be shorter than the number of states
unless the target radix is a power of the automaton prime. -/
theorem foreign_length_bound {p d : ℕ} (hp : p.Prime) (hd : 1<d)
    (foreign : ¬ ∃ e, d=p^e)
    {σ : Type*} [Fintype σ] (M : DFA (Fin p) σ)
    (canonical : ∀ w ∈ M.accepts, Canonical p w)
    (contained : ∀ w ∈ M.accepts, ∃ i, value p w=repunitIndex d i)
    (w : List (Fin p)) (hw : w ∈ M.accepts) : w.length < Fintype.card σ := by
  by_contra! long
  obtain ⟨q,a,b,c,split,_,bne,ha,hb,hc⟩ := M.evalFrom_split long (rfl : M.evalFrom M.start w=M.eval w)
  have h0 : a++c ∈ M.accepts := by
    change M.evalFrom M.start (a++c) ∈ M.accept
    rw [M.evalFrom_of_append,ha,hc]
    exact hw
  have h1 : a++b++c ∈ M.accepts := split ▸ hw
  have h2 : a++b++b++c ∈ M.accepts := by
    change M.evalFrom M.start (a++b++b++c) ∈ M.accept
    simp only [M.evalFrom_of_append,ha,hb,hc]
    exact hw
  have bpos : 0 < b.length := List.length_pos_iff.mpr bne
  have l01 : value p (a++c) < value p (a++b++c) := by
    apply shorter hp.one_lt (canonical _ h1)
    simp only [List.length_append]; omega
  have l12 : value p (a++b++c) < value p (a++b++b++c) := by
    apply shorter hp.one_lt (canonical _ h2)
    simp only [List.length_append]; omega
  have ident : value p (a++b++b++c)+p^b.length*value p (a++c) =
      value p (a++b++c)+p^b.length*value p (a++b++c) := by
    simp only [value_append,List.length_append,pow_add]
    ring
  have dif : value p (a++b++b++c)-value p (a++b++c)=
      p^b.length*(value p (a++b++c)-value p (a++c)) := by
    have := Nat.mul_le_mul_left (p^b.length) l01.le
    rw [Nat.mul_sub]; omega
  obtain ⟨i,hi⟩ := contained _ h0
  obtain ⟨j,hj⟩ := contained _ h1
  obtain ⟨k,hk⟩ := contained _ h2
  rw [hi,hj] at l01
  rw [hj,hk] at l12
  rw [hi,hj,hk] at dif
  exact foreign (prime_base_forced hd hp ((index_mono hd).lt_iff_lt.mp l01)
    ((index_mono hd).lt_iff_lt.mp l12) dif)

#print axioms foreign_length_bound
end GovernedDiscovery.ForeignBase
