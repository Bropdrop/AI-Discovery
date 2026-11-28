import ForeignBaseBound
import PrimeRepunitRigidity
import Mathlib.Data.Nat.Digits.Defs

/-! Connect arbitrary little-endian coefficient machines to the foreign-base
pumping bound. A single extra Boolean tracks whether the high digit is nonzero. -/

namespace GovernedDiscovery.AutomaticRepunitRadix
open GeneralizedParity ForeignBase PowerSeries SparseTail

private theorem value_eq (p : ℕ) (w : List (Fin p)) :
    value p w=Nat.ofDigits p (w.map Fin.val) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [value,List.map_cons,Nat.ofDigits_cons,ih]

private theorem spelling (p : ℕ) (hp : 1<p) (n : ℕ) (hn : 0<n) :
    ∃ (w : List (Fin p)) (a : Fin p), a.val≠0 ∧ value p (w++[a])=n := by
  let digits : List (Fin p) :=
    (Nat.digits p n).attach.map fun z => ⟨z.val,Nat.digits_lt_base hp z.property⟩
  have eq : value p digits=n := by
    rw [value_eq]
    simpa [digits,List.map_map,Function.comp_def] using Nat.ofDigits_digits p n
  have trim (v : List (Fin p)) (hpos : 0<value p v) :
      ∃ (w : List (Fin p)) (a : Fin p), a.val≠0 ∧ value p (w++[a])=value p v := by
    induction v using List.reverseRecOn with
    | nil => simp [value] at hpos
    | append_singleton v a ih =>
      by_cases h : a.val=0
      · have erase : value p (v++[a])=value p v := by simp [value_append,value,h]
        rw [erase] at hpos ⊢
        exact ih hpos
      · exact ⟨v,a,h,rfl⟩
  simpa [eq] using trim digits (eq ▸ hn)

private def machine {p : ℕ} {σ R : Type*} [Zero R] (s : σ) (step : σ → Fin p → σ)
    (output : σ → R) : DFA (Fin p) (σ×Bool) where
  start := (s,false)
  step t a := (step t.1 a,decide (a.val≠0))
  accept := {t | output t.1 ≠ 0 ∧ t.2=true}

private theorem projection {p : ℕ} {σ R : Type*} [Zero R] (s : σ) (step : σ → Fin p → σ)
    (output : σ → R) (w : List (Fin p)) (q : σ×Bool) :
    ((machine s step output).evalFrom q w).1=w.foldl step q.1 := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (step q.1 a,decide (a.val≠0))

private theorem canonical_accept {p : ℕ} {σ R : Type*} [Zero R] (s : σ) (step : σ → Fin p → σ)
    (output : σ → R) (w : List (Fin p)) (h : w ∈ (machine s step output).accepts) :
    Canonical p w := by
  cases w using List.reverseRecOn with
  | nil =>
    change output s≠0 ∧ false=true at h
    simp at h
  | append_singleton v a =>
    rw [DFA.mem_accepts,DFA.eval_append_singleton] at h
    have hflag : decide (a.val≠0)=true := h.2
    have ha : 1≤a.val := Nat.pos_of_ne_zero (of_decide_eq_true hflag)
    refine ⟨by simp,?_⟩
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,value_append,
      value,Nat.mul_zero,Nat.add_zero]
    exact (Nat.le_mul_of_pos_right _ ha).trans (Nat.le_add_left ..)

/-- An off-base machine has only bounded support if every nonzero index is
a positive d-repunit. The bit-tracked machine has twice the original state count. -/
theorem foreign_support_bound {p d : ℕ} (hp : p.Prime) (hd : 1<d)
    (foreign : ¬∃ r, d=p^r) {σ R : Type*} [Fintype σ] [Zero R] (s : σ)
    (step : σ → Fin p → σ) (output : σ → R) (f : ℕ → R)
    (spec : ∀ w : List (Fin p), output (w.foldl step s)=f (Nat.ofDigits p (w.map Fin.val)))
    (thin : ∀ n, f n≠0 → ∃ k, n=repunitIndex d (k+1))
    (n : ℕ) (hn : f n≠0) : n<p^(Fintype.card σ*2) := by
  obtain ⟨k,hk⟩ := thin n hn
  have pos : 0<n := hk ▸ Nat.succ_pos _
  obtain ⟨v,a,ha,he⟩ := spelling p hp.one_lt n pos
  let M := machine s step output
  have all (w : List (Fin p)) : output (M.eval w).1=f (value p w) := by
    rw [value_eq]
    exact (congrArg output (projection s step output w (s,false))).trans (spec w)
  have contained (w : List (Fin p)) (accepted : w∈M.accepts) :
      ∃ i, value p w=repunitIndex d i := by
    have nz : output (M.eval w).1≠0 := accepted.1
    rw [all] at nz
    obtain ⟨i,hi⟩ := thin _ nz
    exact ⟨i+1,hi⟩
  have accepted : v++[a] ∈ M.accepts := by
    change output (M.eval (v++[a])).1≠0 ∧ (M.eval (v++[a])).2=true
    constructor
    · rwa [all,he]
    · rw [DFA.eval_append_singleton]
      exact decide_eq_true ha
  have len := foreign_length_bound hp hd foreign M (canonical_accept s step output) contained _ accepted
  rw [← he]
  exact (value_lt p _).trans_le (Nat.pow_le_pow_right hp.pos (by
    simpa only [Fintype.card_prod,Fintype.card_bool] using len.le))

/-- A finite coefficient machine with unbounded thin support forces the base
to be a power of its reading prime. The coefficient type needs only a zero. -/
theorem radix_forced {p d : ℕ} (hp : p.Prime) (hd : 1<d)
    {σ R : Type*} [Finite σ] [Zero R] (s : σ) (step : σ → Fin p → σ) (output : σ → R)
    (f : ℕ → R)
    (spec : ∀ w : List (Fin p), output (w.foldl step s)=f (Nat.ofDigits p (w.map Fin.val)))
    (thin : ∀ n, f n≠0 → ∃ k, n=repunitIndex d (k+1))
    (unb : ∀ M, ∃ n, M<n ∧ f n≠0) : ∃ r, d=p^r := by
  classical
  let _ := Fintype.ofFinite σ
  by_contra foreign
  obtain ⟨n,big,h⟩ := unb (p^(Fintype.card σ*2))
  exact (Nat.not_lt_of_ge big.le) (foreign_support_bound hp hd foreign s step output f spec thin n h)

/-- Arbitrary positive radix and arbitrary polynomial degree. The coefficient
machine is the only automata-theoretic assumption in this bridge theorem. -/
theorem driver_iff {p d : ℕ} [hp : Fact p.Prime] (hd : 1<d)
    (P : Polynomial (ZMod p)) (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S)
    {σ : Type*} [Finite σ] (s : σ) (step : σ → Fin p → σ) (output : σ → ZMod p)
    (spec : ∀ w : List (Fin p), output (w.foldl step s)=coeff (Nat.ofDigits p (w.map Fin.val)) S) :
    (Thin d S ∧ Unbounded S) ↔ (∃ r, d=p^r) ∧ P.coeff 0≠0 ∧ P.coeff d≠0 ∧
      P=Polynomial.C (P.coeff 0)+Polynomial.C (P.coeff d)*Polynomial.X^d := by
  constructor
  · rintro ⟨thin,unb⟩
    obtain ⟨r,eq⟩ := radix_forced hp.out hd s step output (fun n => coeff n S) spec thin unb
    subst d
    exact ⟨⟨r,rfl⟩,(PrimeRepunitRigidity.unbounded_thin_iff_binomial p r hd P S hS).mp ⟨thin,unb⟩⟩
  · rintro ⟨⟨r,rfl⟩,shape⟩
    exact (PrimeRepunitRigidity.unbounded_thin_iff_binomial p r hd P S hS).mpr shape

#print axioms foreign_support_bound
#print axioms radix_forced
#print axioms driver_iff
end GovernedDiscovery.AutomaticRepunitRadix
