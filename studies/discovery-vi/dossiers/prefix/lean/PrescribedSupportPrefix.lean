import ForeignSourcePrefix
import CompositeRepunitNoHoles
import MixedCRT
import BoundedDFAComparison
import RepunitNumeralDFA
import FiniteDriverDecision

/-! A finite coefficient-prefix decision for a prescribed repunit support. -/
namespace GovernedDiscovery.PrescribedSupportPrefix
open PowerSeries GeneralizedParity SparseTail MultivariateCartier BivariateSource
open ForeignBase

private theorem value_eq_digits (p : ℕ) (w : List (Fin p)) :
    value p w=Nat.ofDigits p (w.map Fin.val) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [value,List.map_cons,Nat.ofDigits_cons,ih]

private theorem spelling (p : ℕ) (hp : 1<p) (n : ℕ) :
    ∃ w : List (Fin p), Nat.ofDigits p (w.map Fin.val)=n := by
  let digits : List (Fin p) :=
    (Nat.digits p n).attach.map fun z => ⟨z.val,Nat.digits_lt_base hp z.property⟩
  exact ⟨digits,by simpa [digits,List.map_map,Function.comp_def] using Nat.ofDigits_digits p n⟩

private theorem short_accepted {α σ : Type*} [Fintype σ] (M : DFA α σ) (w : List α)
    (hw : w∈M.accepts) : ∃ u∈M.accepts, u.length<Fintype.card σ := by
  obtain ⟨u,hu,e⟩ := BoundedDFAComparison.short_representative M M.start w
  exact ⟨u,show M.evalFrom M.start u ∈ M.accept from e ▸ hw,hu⟩

/-- A compatible target is regular in the reading base. Product-state shortening gives
a finite coefficient bound for any extra support point. -/
theorem compatible_prefix (p : ℕ) (hp : p.Prime) (k r : ℕ)
    (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=X*P.eval₂ C S) :
    let b := boxBound (p^k) (numerator P) (denominator P)
    let H := (p^(k+1))^((b+1)^2)
    (∀ n, n<p^(H*((r+1)+3)) → coeff n S≠0 → ∃ j,n=repunitIndex (p^(r+1)) (j+1)) →
      Thin (p^(r+1)) S := by
  classical
  let b := boxBound (p^k) (numerator P) (denominator P)
  let H := (p^(k+1))^((b+1)^2)
  let σ := BoxState (ZMod (p^(k+1))) b
  obtain ⟨_,fσ,_⟩ := SourceCoefficientMachine.source_coefficients p hp k P S hS
  let : Finite σ := fσ
  let := Fintype.ofFinite σ
  obtain ⟨M,cardM,Mok⟩ := SourceCoefficientMachine.source_dfa p hp k P S hS
  let T := RepunitNumeralDFA.automaton p r
  let D := M.inter Tᶜ
  have describes (w : List (Fin p)) : w∈D.accepts ↔
      coeff (value p w) S≠0 ∧ ¬∃ j,value p w=repunitIndex (p^(r+1)) (j+1) := by
    dsimp only [D]
    rw [value_eq_digits,DFA.accepts_inter,DFA.accepts_compl]
    change (_ ∧ ¬w∈T.accepts) ↔ _
    exact and_congr (Mok w) (not_congr (RepunitNumeralDFA.accepts_iff p r hp.one_lt w))
  dsimp only
  intro test n nz
  by_contra bad
  obtain ⟨w,rep⟩:=spelling p hp.one_lt n
  have vr := (value_eq_digits p w).trans rep
  obtain ⟨u,hit,small⟩ := short_accepted D w ((describes w).mpr (vr ▸ ⟨nz,bad⟩))
  have card : Fintype.card σ≤H := by
    rw [←Nat.card_eq_fintype_card]
    exact cardM
  have shorter : u.length≤H*((r+1)+3) := small.le.trans (by
    rw [Fintype.card_prod,RepunitNumeralDFA.card_phase]
    exact Nat.mul_le_mul_right _ card)
  have vshort := (value_lt p u).trans_le (Nat.pow_le_pow_right hp.pos shorter)
  exact ((describes u).mp hit).2 (test _ vshort ((describes u).mp hit).1)


noncomputable def primaryBound (p e d : ℕ) (P : Polynomial (ZMod (p^e))) : ℕ :=
  let b := boxBound (p^(e-1)) (numerator P) (denominator P)
  let H := (p^e)^((b+1)^2)
  p^(H*(d+6))

private theorem primary_prefix (p e d : ℕ) (hp : p.Prime) (he : 0<e) (hd : 1<d)
    (P : Polynomial (ZMod (p^e))) (S : PowerSeries (ZMod (p^e))) (src : S=X*P.eval₂ C S)
    (test : ∀ n,n<primaryBound p e d P → coeff n S≠0 → ∃ j,n=repunitIndex d (j+1)) :
    Thin d S := by
  cases e with
  | zero => omega
  | succ k =>
    let b:=boxBound (p^k) (numerator P) (denominator P)
    let H:=(p^(k+1))^((b+1)^2)
    change ∀ n,n<p^(H*(d+6)) → _ at test
    by_cases compatible : ∃ r,d=p^r
    · obtain ⟨r,hr⟩:=compatible
      cases r with
      | zero => simp_all
      | succ r =>
        subst d
        apply compatible_prefix p hp k r P S src
        intro n below
        apply test n (below.trans_le (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left H ?_)))
        have : r+1 < p^(r+1) := Nat.lt_pow_self hp.one_lt
        omega
    · apply ForeignSourcePrefix.source_prefix p d hp hd k compatible P S src
      intro n below
      apply test n (below.trans_le (Nat.pow_le_pow_right hp.pos ?_))
      rw [Nat.mul_comm 6 H]
      exact Nat.mul_le_mul_left _ (by omega)

noncomputable def bound (m d : ℕ) (P : Polynomial (ZMod m)) : ℕ :=
  m.primeFactors.sup fun p => primaryBound p (m.factorization p) d (P.map (MixedCRT.reduction m p))

/-- Thin support is equivalent to finite prefix containment, with a bound computed
from the original driver and the prescribed radix. -/
theorem thin_iff_prefix (m d : ℕ) (hm : 0<m) (hd : 1<d) (P : Polynomial (ZMod m))
    (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    Thin d S ↔ ∀ n,n<bound m d P → coeff n S≠0 → ∃ j,n=repunitIndex d (j+1) := by
  refine ⟨fun h n _ => h n,?_⟩
  intro test n nz
  obtain ⟨p,hp,hit⟩:=(MixedCRT.coeff_nonzero_iff hm.ne' S n).mp nz
  let f := MixedCRT.reduction m p
  have pr := Nat.prime_of_mem_primeFactors hp
  have ep := pr.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
  have reduced : map f S=X*(P.map f).eval₂ C (map f S) := by
    rw [PolynomialRigidity.solution_unique P src,SourceCoefficientMachine.map_solution]
    exact PolynomialRigidity.solution_equation _
  apply primary_prefix p (m.factorization p) d pr ep hd (P.map f) (map f S) reduced _ n hit
  intro i small hi
  apply test i (small.trans_le (Finset.le_sup (f:=fun t =>
    primaryBound t (m.factorization t) d (P.map (MixedCRT.reduction m t))) hp))
  exact (MixedCRT.coeff_nonzero_iff hm.ne' S i).mpr ⟨p,hp,hi⟩

/-- Exact full positive-repunit support, uniformly in the modulus, slope, degree
and target radix, is decided by an arithmetic infinitude check and finite containment. -/
theorem exact_iff_finite_test (m c d : ℕ) (hm : 0<m) (hd : 1<d)
    (higher : List ℕ) (P : Polynomial (ZMod m)) (hc : P.coeff 0=(c : ZMod m))
    (deg : P.natDegree≤higher.length)
    (coef : ∀ j<higher.length, P.coeff (j+1)=(higher[j]?.getD 0 : ℕ))
    (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    (∀ n, coeff n S≠0 ↔ ∃ j,n=repunitIndex d (j+1)) ↔
      FiniteDriver.finiteSupportB m c higher=false ∧
      ∀ n,n<bound m d P → coeff n S≠0 → ∃ j,n=repunitIndex d (j+1) := by
  rw [←CompositeRepunitNoHoles.thin_unbounded_iff_exact m c d hm hd P hc S src,
    thin_iff_prefix m d hm hd P S src,PrimeSupportWitness.unbounded_iff_not_polynomial,
    ←FiniteDriver.finiteSupportB_iff m c hm higher P hc deg coef S src]
  cases FiniteDriver.finiteSupportB m c higher <;> simp

/-- Only the modulus, prescribed radix and original polynomial are inputs.
The first finite test witnesses infinitude and the coefficient prefix detects all leaks. -/
theorem prescribed_support_iff (m d : ℕ) (hm : 0<m) (hd : 1<d) (P : Polynomial (ZMod m)) :
    let c := (P.coeff 0).val
    (∀ n,coeff n (PolynomialRigidity.solution P)≠0 ↔ ∃ j,n=repunitIndex d (j+1)) ↔
      (∃ p∈(m/m.gcd c).primeFactors, ∃ j<P.natDegree, ¬p∣(P.coeff (j+1)).val*c^j) ∧
      ∀ n,n<bound m d P → coeff n (PolynomialRigidity.solution P)≠0 → ∃ j,n=repunitIndex d (j+1) := by
  dsimp only
  let : NeZero m := ⟨hm.ne'⟩
  have hc := (ZMod.natCast_zmod_val (P.coeff 0)).symm
  have src := PolynomialRigidity.solution_equation P
  rw [←CompositeRepunitNoHoles.thin_unbounded_iff_exact m _ d hm hd P hc _ src,
    thin_iff_prefix m d hm hd P _ src, PrimeSupportWitness.unbounded_iff_not_polynomial,
    FiniteDriver.finite_iff_bounded_test m _ hm P hc _ src]
  push Not
  exact and_comm

#print axioms prescribed_support_iff
#print axioms compatible_prefix
#print axioms thin_iff_prefix
#print axioms exact_iff_finite_test
end GovernedDiscovery.PrescribedSupportPrefix
