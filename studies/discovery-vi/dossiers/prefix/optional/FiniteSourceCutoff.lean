import ForeignSourcePrefix
import FiniteDriverCore

/-! A universal numerical bound for the last nonzero coefficient of any
finite-support prime-power implicit source. -/

namespace GovernedDiscovery.FiniteSourceCutoff
open ForeignBase ForeignSourcePrefix GeneralizedParity MultivariateCartier BivariateSource PowerSeries FiniteDriver

/-- A reachable loop grows an accepted word arbitrarily while keeping its endpoint. -/
theorem grow {α σ : Type*} [Fintype σ] (M : DFA α σ) (w : List α)
    (hw : w∈M.accepts) (long : Fintype.card σ≤w.length) (t : ℕ) :
    ∃ u∈M.accepts, w.length+t≤u.length := by
  induction t with
  | zero => exact ⟨w,hw,by omega⟩
  | succ t ih =>
    obtain ⟨v,hv,hvlen⟩ := ih
    obtain ⟨q,a,b,c,split,_,bne,ha,hb,hc⟩ :=
      M.evalFrom_split (show Fintype.card σ≤v.length by omega) (rfl : M.evalFrom M.start v=M.eval v)
    refine ⟨a++b++b++c,?_,?_⟩
    · change M.evalFrom M.start (a++b++b++c) ∈ M.accept
      simp only [M.evalFrom_of_append,ha,hb,hc]
      exact hv
    · rw [split] at hvlen
      have pos := List.length_pos_iff.mpr bne
      simp only [List.length_append] at hvlen ⊢
      omega

/-- If canonical accepted values are bounded at all, every accepted word is
strictly shorter than the number of states. -/
theorem canonical_finite_bound {p : ℕ} (hp : 1<p) {σ : Type*} [Fintype σ]
    (M : DFA (Fin p) σ) (canonical : ∀ w∈M.accepts, Canonical p w)
    (bounded : ∃ B, ∀ w∈M.accepts, value p w≤B)
    (w : List (Fin p)) (hw : w∈M.accepts) : w.length<Fintype.card σ := by
  by_contra! long
  obtain ⟨B,bound⟩ := bounded
  obtain ⟨u,hu,large⟩ := grow M w hw long (B+1)
  have he := (canonical u hu).2
  have small := bound u hu
  have increasing : u.length-1<p^(u.length-1) := Nat.lt_pow_self hp
  omega

private theorem numerical (p : ℕ) (w : List (Fin p)) :
    value p w=Nat.ofDigits p (w.map Fin.val) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [value,List.map_cons,Nat.ofDigits_cons,ih]

/-- In any finite-support source, every nonzero index lies below p^(2H),
where H is the source's explicit Cartesian polynomial-box bound. -/
theorem source_cutoff (p : ℕ) (hp : p.Prime) (k : ℕ)
    (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=X*P.eval₂ C S) (finite : IsPolynomialSeries S) :
    let b:=boxBound (p^k) (numerator P) (denominator P)
    let H:=(p^(k+1))^((b+1)^2)
    ∀ n, coeff n S≠0 → n<p^(2*H) := by
  classical
  let b:=boxBound (p^k) (numerator P) (denominator P)
  let H:=(p^(k+1))^((b+1)^2)
  let σ := BoxState (ZMod (p^(k+1))) b
  let _ : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let _ := Fintype.ofFinite σ
  obtain ⟨M,bound,spec⟩ := SourceCoefficientMachine.source_dfa p hp k P S hS
  change Nat.card σ≤H at bound
  rw [Nat.card_eq_fintype_card] at bound
  let A := M.inter (guard p)
  have guard_eq (w : List (Fin p)) : w∈A.accepts ↔ w∈M.accepts ∧ w∈(guard p).accepts := by
    rw [show A=M.inter (guard p) by rfl,DFA.accepts_inter]; rfl
  have canon (w : List (Fin p)) (hw : w∈A.accepts) : Canonical p w :=
    guard_canonical p w ((guard_eq w).mp hw).2
  obtain ⟨B,zero⟩ := (polynomial_iff_eventually_zero S).mp finite
  have bounded (w : List (Fin p)) (hw : w∈A.accepts) : value p w≤B := by
    have nz := (spec w).mp ((guard_eq w).mp hw).1
    by_contra! h
    exact nz ((numerical p w) ▸ zero _ h)
  change ∀ n, coeff n S≠0 → n<p^(2*H)
  intro n hn
  by_cases nzero : n=0
  · subst n
    exact Nat.pow_pos hp.pos
  obtain ⟨w,hg,eq⟩ := guard_covers p hp.one_lt n (Nat.pos_of_ne_zero nzero)
  have accepted : w∈A.accepts := (guard_eq w).mpr ⟨(spec w).mpr (by rwa [←numerical,eq]),hg⟩
  have len:=canonical_finite_bound hp.one_lt A canon ⟨B,bounded⟩ w accepted
  change w.length<Fintype.card (σ×Bool) at len
  simp only [Fintype.card_prod,Fintype.card_bool] at len
  rw [←eq]
  exact (value_lt p w).trans_le (Nat.pow_le_pow_right hp.pos (by omega))

#print axioms canonical_finite_bound
#print axioms source_cutoff
end GovernedDiscovery.FiniteSourceCutoff
