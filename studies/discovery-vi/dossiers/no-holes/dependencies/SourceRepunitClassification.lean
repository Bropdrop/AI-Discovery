import SourceCoefficientMachine
import AutomaticRepunitRadix

/-! Unbounded repunit support determines both the radix and the entire polynomial
driver over a prime field. The prime-power source theorem gives an explicit
finite support cutoff whenever the prescribed radix is foreign. -/

namespace GovernedDiscovery.SourceRepunitClassification
open PowerSeries MultivariateCartier BivariateSource SparseTail
open SourceCoefficientMachine AutomaticRepunitRadix

/-- An explicit numerical bound on every nonzero index for a prime-power
source supported on repunits in a foreign base. -/
theorem foreign_source_cutoff {p d : ℕ} (hp : p.Prime) (hd : 1<d) (k : ℕ)
    (foreign : ¬ ∃ r, d=p^r) (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=X*P.eval₂ C S) (thin : Thin d S) (n : ℕ) (hn : coeff n S≠0) :
    let b := boxBound (p^k) (numerator P) (denominator P)
    n < p^(((p^(k+1))^((b+1)^2))*2) := by
  classical
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let b := boxBound (p^k) (numerator P) (denominator P)
  let σ := BoxState (ZMod (p^(k+1))) b
  obtain ⟨start,finite,spec⟩ := source_coefficients p hp k P S hS
  let : Finite σ := finite
  let := Fintype.ofFinite σ
  have small := foreign_support_bound hp hd foreign (σ:=σ) start (boxStep p (p^k) b (denominator P))
    (fun s => MvPolynomial.coeff 0 s.val) (fun i => coeff i S) spec thin n hn
  have card : Fintype.card σ ≤ (p^(k+1))^((b+1)^2) := by
    rw [← Nat.card_eq_fintype_card]
    exact box_state_card_le _ _
  exact small.trans_le (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right 2 card))

/-- The existence of a common base is forced already over a prime power. -/
theorem source_radix_forced {p d : ℕ} (hp : p.Prime) (hd : 1<d) (k : ℕ)
    (P : Polynomial (ZMod (p^(k+1)))) (S : PowerSeries (ZMod (p^(k+1))))
    (hS : S=X*P.eval₂ C S) (thin : Thin d S) (unb : Unbounded S) : ∃ r, d=p^r := by
  obtain ⟨start,finite,spec⟩ := source_coefficients p hp k P S hS
  exact radix_forced hp hd start _ (fun s => MvPolynomial.coeff 0 s.val)
    (fun i => coeff i S) spec thin unb

/-- Every polynomial driver and every radix d>1. Unbounded support contained
in the positive d-repunits forces both the prime-power radix and the binomial
driver. Conversely these conditions suffice. -/
theorem unbounded_thin_iff {p d : ℕ} [hp : Fact p.Prime] (hd : 1<d)
    (P : Polynomial (ZMod p)) (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S) :
    (Thin d S ∧ Unbounded S) ↔ (∃ r, d=p^r) ∧ P.coeff 0≠0 ∧ P.coeff d≠0 ∧
      P=Polynomial.C (P.coeff 0)+Polynomial.C (P.coeff d)*Polynomial.X^d := by
  have primeMachine := source_coefficients p hp.out 0
  rw [show p^(0+1) = p by simp] at primeMachine
  obtain ⟨start,finite,spec⟩ := primeMachine P S hS
  exact driver_iff hd P S hS start _ (fun s => MvPolynomial.coeff 0 s.val) spec

/-- In the unbounded case there are no holes. The coefficients along the support
are the geometric progression determined by the two surviving driver terms. -/
theorem no_holes_and_values {p d : ℕ} [hp : Fact p.Prime] (hd : 1<d)
    (P : Polynomial (ZMod p)) (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S)
    (thin : Thin d S) (unb : Unbounded S) :
    (∀ n, coeff n S≠0 ↔ ∃ k, n=GeneralizedParity.repunitIndex d (k+1)) ∧
    ∀ k, coeff (GeneralizedParity.repunitIndex d (k+1)) S=P.coeff 0*(P.coeff d)^k := by
  obtain ⟨⟨r,rfl⟩,_⟩ := (unbounded_thin_iff hd P S hS).mp ⟨thin,unb⟩
  exact PrimeRepunitRigidity.no_holes_and_values p r hd P S hS thin unb

#print axioms no_holes_and_values
#print axioms foreign_source_cutoff
#print axioms source_radix_forced
#print axioms unbounded_thin_iff
end GovernedDiscovery.SourceRepunitClassification
