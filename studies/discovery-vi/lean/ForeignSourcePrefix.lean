import ForeignPrefixTest
import SourceCoefficientMachine
import SparseRepunitTail

/-! A numerical coefficient cutoff for foreign-base repunit containment of a
prime-power polynomial implicit source. -/

namespace GovernedDiscovery.ForeignSourcePrefix
open ForeignBase ForeignPrefixTest GeneralizedParity MultivariateCartier BivariateSource PowerSeries

private theorem numerical (p : ℕ) (w : List (Fin p)) :
    value p w=Nat.ofDigits p (w.map Fin.val) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [value,List.map_cons,Nat.ofDigits_cons,ih]

/-- The canonical guard tracks whether the most significant digit so far is nonzero. -/
def guard (p : ℕ) : DFA (Fin p) Bool :=
  ⟨fun _ a => decide (a.val≠0),false,{s | s=true}⟩

theorem guard_canonical (p : ℕ) (w : List (Fin p)) (hw : w∈(guard p).accepts) :
    Canonical p w := by
  cases w using List.reverseRecOn with
  | nil => change false=true at hw; cases hw
  | append_singleton v a =>
    rw [DFA.mem_accepts,DFA.eval_append_singleton] at hw
    have hr : 1≤a.val := Nat.pos_of_ne_zero (of_decide_eq_true hw)
    refine ⟨by simp,?_⟩
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,value_append,
      value,Nat.mul_zero,Nat.add_zero]
    exact (Nat.le_mul_of_pos_right _ hr).trans (Nat.le_add_left ..)

theorem guard_covers (p : ℕ) (hp : 1<p) (n : ℕ) (hn : 0<n) :
    ∃ w∈(guard p).accepts, value p w=n := by
  have trim (v : List (Fin p)) (hv : 0<value p v) :
      ∃ w∈(guard p).accepts, value p w=value p v := by
    induction v using List.reverseRecOn with
    | nil => simp [value] at hv
    | append_singleton v a ih =>
      by_cases ha : a.val=0
      · have eq : value p (v++[a])=value p v := by simp [value_append,value,ha]
        rw [eq] at hv ⊢
        exact ih hv
      · refine ⟨v++[a],?_,rfl⟩
        rw [DFA.mem_accepts,DFA.eval_append_singleton]
        exact decide_eq_true ha
  have eq : value p (digits p hp n)=n := (numerical ..).trans (digits_value ..)
  obtain ⟨w,h,e⟩ := trim _ (eq ▸ hn)
  exact ⟨w,h,e.trans eq⟩

private theorem inter_accept {p : ℕ} {σ : Type} (M : DFA (Fin p) σ) (w : List (Fin p)) :
    w∈(M.inter (guard p)).accepts ↔ w∈M.accepts ∧ w∈(guard p).accepts := by
  rw [DFA.accepts_inter]
  rfl

/-- The test uses only coefficients below p^(6H), where H is a uniform
upper bound for the unguarded Cartier state count. -/
theorem source_prefix (p d : ℕ) (hp : p.Prime) (hd : 1<d) (k : ℕ) (foreign : ¬∃ r,d=p^r)
    (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=X*P.eval₂ C S) :
    let b:=boxBound (p^k) (numerator P) (denominator P)
    let H:=(p^(k+1))^((b+1)^2)
    (∀ n, n<p^(6*H) → coeff n S≠0 → ∃ j,n=repunitIndex d (j+1)) → SparseTail.Thin d S := by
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
  change (∀ n,n<p^(6*H) → coeff n S≠0 → ∃ j,n=repunitIndex d (j+1)) → SparseTail.Thin d S
  intro test n hn
  have canon (w : List (Fin p)) (hw : w∈A.accepts) : Canonical p w :=
    guard_canonical p w ((inter_accept M w).mp hw).2
  have supported (w : List (Fin p)) (hw : w∈A.accepts) : coeff (value p w) S≠0 := by
    rw [numerical]
    exact (spec w).mp ((inter_accept M w).mp hw).1
  have words (w : List (Fin p)) (hw : w∈A.accepts) (hl : w.length<3*Fintype.card (σ×Bool)) :
      ∃ i,value p w=repunitIndex d i := by
    simp only [Fintype.card_prod,Fintype.card_bool] at hl
    have cutoff : value p w < p^(6*H) :=
      (value_lt p w).trans_le (Nat.pow_le_pow_right hp.pos (by omega))
    obtain ⟨j,hj⟩ := test _ cutoff (supported w hw)
    exact ⟨j+1,hj⟩
  by_cases nz : n=0
  · subst n
    exact test 0 (Nat.pow_pos hp.pos) hn
  obtain ⟨w,hg,eq⟩ := guard_covers p hp.one_lt n (Nat.pos_of_ne_zero nz)
  have accepted : w∈A.accepts := (inter_accept M w).mpr ⟨(spec w).mpr (by rwa [← numerical,eq]),hg⟩
  obtain ⟨j,hj⟩ := (contained_iff_short_test hp hd foreign A canon).mpr words w accepted
  cases j with
  | zero => exact (nz (by simpa [repunitIndex,eq] using hj)).elim
  | succ j => exact ⟨j,eq.symm.trans hj⟩

#print axioms guard_covers
#print axioms source_prefix
end GovernedDiscovery.ForeignSourcePrefix
