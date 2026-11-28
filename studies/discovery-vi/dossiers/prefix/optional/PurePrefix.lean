import PrescribedSupportPrefix
import FiniteSourceCutoff

namespace GovernedDiscovery.PrescribedSupportPrefix
open PowerSeries GeneralizedParity SparseTail FiniteDriver MultivariateCartier BivariateSource

private theorem finite_primary (p e d : ℕ) (hp : p.Prime) (ep : 0<e)
    (P : Polynomial (ZMod (p^e))) (S : PowerSeries (ZMod (p^e))) (src : S=X*P.eval₂ C S)
    (fin : IsPolynomialSeries S) (n : ℕ) (nz : coeff n S≠0) : n<primaryBound p e d P := by
  cases e with
  | zero => omega
  | succ k =>
    let H:=(p^(k+1))^((boxBound (p^k) (numerator P) (denominator P)+1)^2)
    have small:=FiniteSourceCutoff.source_cutoff p hp k P S src fin n nz
    change n<p^(2*H) at small
    change n<p^(H*(d+6))
    apply small.trans_le (Nat.pow_le_pow_right hp.pos ?_)
    rw [Nat.mul_comm 2 H]
    exact Nat.mul_le_mul_left _ (by omega)

theorem finite_cutoff (m d : ℕ) (hm : 0<m) (P : Polynomial (ZMod m))
    (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) (fin : IsPolynomialSeries S)
    (n : ℕ) (nz : coeff n S≠0) : n<bound m d P := by
  obtain ⟨p,hp,hit⟩:=(MixedCRT.coeff_nonzero_iff hm.ne' S n).mp nz
  let f := MixedCRT.reduction m p
  have pr := Nat.prime_of_mem_primeFactors hp
  have ep := pr.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
  have reduced : map f S=X*(P.map f).eval₂ C (map f S) := by
    rw [PolynomialRigidity.solution_unique P src,SourceCoefficientMachine.map_solution]
    exact PolynomialRigidity.solution_equation _
  have ffin : IsPolynomialSeries (map f S) := by
    obtain ⟨t,zero⟩ := (polynomial_iff_eventually_zero S).mp fin
    exact (polynomial_iff_eventually_zero _).mpr ⟨t,fun j hj => by rw [coeff_map,zero j hj,map_zero]⟩
  exact (finite_primary p _ d pr ep _ _ reduced ffin n hit).trans_le
    (Finset.le_sup (f:=fun t => primaryBound t (m.factorization t) d (P.map (MixedCRT.reduction m t))) hp)

private theorem nearby (d B : ℕ) (hd : 1<d) :
    ∃ k, B<repunitIndex d (k+1) ∧ repunitIndex d (k+1)≤d*B+1 := by
  have lower (j : ℕ) : j≤repunitIndex d j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [repunitIndex_succ_add]
      have : 0<d^j := Nat.pow_pos (by omega)
      omega
  have existsBig : ∃ j,B<repunitIndex d j := ⟨B+1,lower _⟩
  have big := Nat.find_spec existsBig
  have eq : Nat.find existsBig ≠ 0 := by
    intro z
    rw [z] at big
    simp [repunitIndex] at big
  obtain ⟨k,he⟩ := Nat.exists_eq_succ_of_ne_zero eq
  have small := Nat.find_min existsBig (m:=k) (by omega)
  rw [he] at big
  refine ⟨k,big,?_⟩
  rw [repunitIndex]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.le_of_not_gt small)) 1

/-- No separate infinitude test is required when both inclusions are checked through
degree d*B+1. Every finite support ends before B and a target occurs just above B. -/
theorem exact_iff_only_coefficients (m d : ℕ) (hm : 0<m) (hd : 1<d) (P : Polynomial (ZMod m)) :
    let S := PolynomialRigidity.solution P
    let B := bound m d P
    (∀ n,coeff n S≠0 ↔ ∃ k,n=repunitIndex d (k+1)) ↔
      ∀ n,n≤d*B+1 → (coeff n S≠0 ↔ ∃ k,n=repunitIndex d (k+1)) := by
  dsimp only
  let S:=PolynomialRigidity.solution P
  let B:=bound m d P
  have src:=PolynomialRigidity.solution_equation P
  refine ⟨fun h n _ => h n,?_⟩
  intro test
  let : NeZero m:=⟨hm.ne'⟩
  have hc:=(ZMod.natCast_zmod_val (P.coeff 0)).symm
  apply (CompositeRepunitNoHoles.thin_unbounded_iff_exact m _ d hm hd P hc _ src).mp
  constructor
  · apply (thin_iff_prefix m d hm hd P _ src).mpr
    intro n small
    have := Nat.le_mul_of_pos_left B (by omega : 0<d)
    exact (test n (by change n≤d*B+1; change n<B at small; omega)).mp
  · apply (PrimeSupportWitness.unbounded_iff_not_polynomial _).mpr
    intro fin
    obtain ⟨k,big,small⟩:=nearby d B hd
    have nz := (test _ small).mpr ⟨k,rfl⟩
    exact (Nat.not_lt_of_ge big.le) (finite_cutoff m d hm P S src fin _ nz)

#print axioms exact_iff_only_coefficients
end GovernedDiscovery.PrescribedSupportPrefix
