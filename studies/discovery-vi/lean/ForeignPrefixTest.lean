import ForeignBaseBound

/-! A short, finite test for containment of canonical accepted words in a
foreign repunit language. The state count here includes the canonicality guard. -/

namespace GovernedDiscovery.ForeignPrefixTest
open ForeignBase GeneralizedParity RepunitGap

/-- Any accepted word of length at least the number of states has an
accepted witness with length between s and 2s-1. -/
theorem intermediate_word {α σ : Type*} [Fintype σ] (M : DFA α σ)
    (w : List α) (accepted : w∈M.accepts) (long : Fintype.card σ≤w.length) :
    ∃ v∈M.accepts, Fintype.card σ≤v.length ∧ v.length<2*Fintype.card σ := by
  by_cases short : w.length<2*Fintype.card σ
  · exact ⟨w,accepted,long,short⟩
  obtain ⟨q,a,b,c,split,bound,bne,ha,_,hc⟩ :=
    M.evalFrom_split long (rfl : M.evalFrom M.start w=M.eval w)
  have small : (a++c).length<w.length := by
    have positive := List.length_pos_iff.mpr bne
    simp only [split,List.length_append]
    omega
  have stillLong : Fintype.card σ≤(a++c).length := by
    rw [split] at short
    simp only [List.length_append] at short ⊢
    omega
  have keeps : a++c∈M.accepts := by
    change M.evalFrom M.start (a++c) ∈ M.accept
    rw [M.evalFrom_of_append,ha,hc]
    exact accepted
  exact intermediate_word M (a++c) keeps stillLong
termination_by w.length
decreasing_by exact small

private theorem shorter_value {p : ℕ} (hp : 1<p) {v w : List (Fin p)} (hw : Canonical p w)
    (h : v.length < w.length) : value p v < value p w :=
  (value_lt p v).trans_le ((Nat.pow_le_pow_right (by omega)
    (show v.length≤w.length-1 by omega)).trans hw.2)

private theorem indices_increase {d : ℕ} (hd : 1<d) : StrictMono (repunitIndex d) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [repunitIndex_succ_add]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))

/-- Finite containment up to word length 3s-1 forces all accepted words
to have length at most s-1, for canonical machines and a foreign radix. -/
theorem bounded_prefix_forces_short {p d : ℕ} (hp : p.Prime) (hd : 1<d)
    (foreign : ¬∃ r, d=p^r) {σ : Type*} [Fintype σ] (M : DFA (Fin p) σ)
    (canonical : ∀ w∈M.accepts, Canonical p w)
    (test : ∀ w∈M.accepts, w.length<3*Fintype.card σ → ∃ i, value p w=repunitIndex d i)
    (w : List (Fin p)) (hw : w∈M.accepts) : w.length<Fintype.card σ := by
  by_contra! long
  obtain ⟨u,hu,ulo,uhi⟩ := intermediate_word M w hw long
  obtain ⟨q,a,b,c,split,bbound,bne,ha,hb,hc⟩ :=
    M.evalFrom_split ulo (rfl : M.evalFrom M.start u=M.eval u)
  have h0 : a++c ∈ M.accepts := by
    change M.evalFrom M.start (a++c) ∈ M.accept
    rw [M.evalFrom_of_append,ha,hc]
    exact hu
  have h1 : a++b++c ∈ M.accepts := split ▸ hu
  have h2 : a++b++b++c ∈ M.accepts := by
    change M.evalFrom M.start (a++b++b++c) ∈ M.accept
    simp only [M.evalFrom_of_append,ha,hb,hc]
    exact hu
  have bpos := List.length_pos_iff.mpr bne
  rw [split] at uhi
  simp only [List.length_append] at uhi
  obtain ⟨i,hi⟩ := test _ h0 (by simp only [List.length_append]; omega)
  obtain ⟨j,hj⟩ := test _ h1 (by simp only [List.length_append]; omega)
  obtain ⟨k,hk⟩ := test _ h2 (by simp only [List.length_append]; omega)
  have l01 : value p (a++c) < value p (a++b++c) :=
    shorter_value hp.one_lt (canonical _ h1) (by simp only [List.length_append]; omega)
  have l12 : value p (a++b++c) < value p (a++b++b++c) :=
    shorter_value hp.one_lt (canonical _ h2) (by simp only [List.length_append]; omega)
  have ident : value p (a++b++b++c)+p^b.length*value p (a++c) =
      value p (a++b++c)+p^b.length*value p (a++b++c) := by
    simp only [value_append,List.length_append,pow_add]
    ring
  have dif : value p (a++b++b++c)-value p (a++b++c)=
      p^b.length*(value p (a++b++c)-value p (a++c)) := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (p^b.length) l01.le
    omega
  rw [hi,hj] at l01
  rw [hj,hk] at l12
  rw [hi,hj,hk] at dif
  exact foreign (prime_base_forced hd hp ((indices_increase hd).lt_iff_lt.mp l01)
    ((indices_increase hd).lt_iff_lt.mp l12) dif)

/-- Direct finite-test equivalence with global containment. -/
theorem contained_iff_short_test {p d : ℕ} (hp : p.Prime) (hd : 1<d)
    (foreign : ¬∃ r, d=p^r) {σ : Type*} [Fintype σ] (M : DFA (Fin p) σ)
    (canonical : ∀ w∈M.accepts, Canonical p w) :
    (∀ w∈M.accepts, ∃ i, value p w=repunitIndex d i) ↔
      ∀ w∈M.accepts, w.length<3*Fintype.card σ → ∃ i, value p w=repunitIndex d i := by
  constructor
  · exact fun h w hw _ => h w hw
  · intro test w hw
    have short := bounded_prefix_forces_short hp hd foreign M canonical test w hw
    exact test w hw (by omega)

#print axioms intermediate_word
#print axioms bounded_prefix_forces_short
#print axioms contained_iff_short_test
end GovernedDiscovery.ForeignPrefixTest
