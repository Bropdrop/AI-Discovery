import RepunitDegreeDescent

/-! The binomial driver and exact amplitude are forced by unbounded thinness. -/

namespace GovernedDiscovery.PrimeRepunitRigidity
open PowerSeries GeneralizedParity SparseTail LacunaryComposition RepunitDegreeDescent

private theorem shape (p r : ℕ) [Fact p.Prime] (hd : 1<p^r) (P : Polynomial (ZMod p))
    (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S) (thin : Thin (p^r) S) (unb : Unbounded S) :
    P.coeff 0 ≠ 0 ∧ P.coeff (p^r) ≠ 0 ∧
    P=Polynomial.C (P.coeff 0)+Polynomial.C (P.coeff (p^r))*Polynomial.X^(p^r) := by
  let d := p^r
  have hp : 0<d := by change 0<p^r; omega
  have degree : P.natDegree=d := degree_eq_of_unbounded_thin p r hd P S hS thin unb
  have nz : P.coeff 0≠0 := by
    intro hz
    have eq : (0 : PowerSeries (ZMod p))=X*P.eval₂ C 0 := by simp [Polynomial.eval₂_at_zero,hz]
    have same := (PolynomialRigidity.solution_unique P hS).trans (PolynomialRigidity.solution_unique P eq).symm
    obtain ⟨n,_,nonzero⟩ := unb 0
    exact nonzero (by simp [same])
  have pnz : P≠0 := fun h => nz (by simp [h])
  have top : P.coeff d≠0 := by
    rw [←degree,Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr pnz
  let V := C (coeff 1 S)+tail d S
  have hV : S=X*expand d hp.ne' V := by
    rw [show V=C (coeff 1 S)+tail d S by rfl,map_add,expand_C]
    exact decompose hd thin
  have initial : constantCoeff S=0 := by simpa using congrArg constantCoeff hS
  have first : coeff 1 S=P.coeff 0 := by
    have e := congrArg (coeff (0+1)) hS
    rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,Polynomial.hom_eval₂,
      initial,Polynomial.eval₂_at_zero] at e
    simpa using e
  have vnz : constantCoeff V≠0 := by
    have z : constantCoeff (tail d S)=0 := by simpa only [coeff_zero_eq_constantCoeff] using coeff_zero_tail d S
    simpa [V,z,first] using nz
  have evalS : P.eval₂ C S=expand d hp.ne' V := X_mul_cancel (hS.symm.trans hV)
  have sparse := polynomial_residues d hp V S hV vnz P fun n nd => by
    rw [evalS,coeff_expand_of_not_dvd _ _ _ nd]
  refine ⟨nz,top,?_⟩
  ext j
  rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  by_cases z : j=0
  · subst j; simp [show 0≠p^r by omega]
  by_cases eq : j=d
  · subst j; change P.coeff d = (if d=0 then P.coeff 0 else 0)+ P.coeff d*(if d=d then 1 else 0); simp [hp.ne']
  by_cases lo : j<d
  · have nd : ¬d∣j := fun h => (Nat.not_le_of_lt lo) (Nat.le_of_dvd (by omega) h)
    simp [z,show j≠p^r from eq,sparse j nd]
  · have zero := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j)
    simp [zero,z,show j≠p^r from eq]

/-- In a prime field, a binomial q-Frobenius equation extrapolates every amplitude exactly.
For zero c or zero a the same formulas describe the corresponding finite or empty support. -/
theorem binomial_amplitudes (p r : ℕ) [Fact p.Prime] (hd : 1<p^r) (c a : ZMod p)
    (S : PowerSeries (ZMod p)) (hS : S=X*(C c+C a*S^(p^r))) :
    (∀ k, coeff (repunitIndex (p^r) (k+1)) S=c*a^k) ∧ Thin (p^r) S := by
  let d := p^r
  have hpos : 0<d := by change 0<p^r; omega
  have lift : S=X*(C c+C a*expand d hpos.ne' S) := by simpa only [field_power_expand p r] using hS
  have z0 : coeff 0 S=0 := by simpa only [coeff_zero_X_mul] using congrArg (coeff 0) lift
  have step (n : ℕ) : coeff (n+1) S =
      (if n=0 then c else 0) + a*coeff n (expand d hpos.ne' S) := by
    simpa only [coeff_succ_X_mul,map_add,coeff_C,coeff_C_mul] using congrArg (coeff (n+1)) lift
  have start : coeff 1 S=c := by
    have e := step 0
    have ez : coeff 0 (expand d hpos.ne' S) = coeff 0 S := by
      simpa only [Nat.mul_zero] using coeff_expand_mul d hpos.ne' S 0
    simpa [ez,z0] using e
  have idxpos (k : ℕ) : 0<repunitIndex d (k+1) := Nat.succ_pos _
  constructor
  · intro k
    induction k with
    | zero => simpa [repunitIndex,d] using start
    | succ k ih =>
      change coeff (d*repunitIndex d (k+1)+1) S=c*a^(k+1)
      rw [step, if_neg (Nat.mul_pos hpos (idxpos k)).ne',zero_add,coeff_expand_mul,ih,pow_succ]
      ring
  · intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      cases n with
      | zero => exact (hn z0).elim
      | succ n =>
        by_cases nz : n=0
        · subst n; exact ⟨0,by simp [repunitIndex]⟩
        rw [step,if_neg nz,zero_add] at hn
        by_cases dv : d∣n
        · obtain ⟨j,rfl⟩ := dv
          rw [coeff_expand_mul] at hn
          have ne : coeff j S≠0 := fun h => hn (by rw [h,mul_zero])
          have bound := Nat.le_mul_of_pos_left j hpos
          obtain ⟨k,eq⟩ := ih j (by omega) ne
          exact ⟨k+1,by change d*j+1=d*repunitIndex d (k+1)+1; rw [eq]⟩
        · rw [coeff_expand_of_not_dvd _ _ _ dv,mul_zero] at hn
          exact (hn rfl).elim

/-- Complete unrestricted-degree characterization: an unbounded subset of the positive
repunits forces a binomial, and all those repunits are actually occupied. -/
theorem unbounded_thin_iff_binomial (p r : ℕ) [Fact p.Prime] (hd : 1<p^r)
    (P : Polynomial (ZMod p)) (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S) :
    (Thin (p^r) S ∧ Unbounded S) ↔
    P.coeff 0≠0 ∧ P.coeff (p^r)≠0 ∧
      P=Polynomial.C (P.coeff 0)+Polynomial.C (P.coeff (p^r))*Polynomial.X^(p^r) := by
  constructor
  · rintro ⟨thin,u⟩; exact shape p r hd P S hS thin u
  · rintro ⟨hc,ha,formula⟩
    have eq : S=X*(C (P.coeff 0)+C (P.coeff (p^r))*S^(p^r)) := by
      convert hS using 2
      conv_rhs => rw [formula]
      simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow]
    obtain ⟨values,thin⟩ := binomial_amplitudes p r hd _ _ S eq
    refine ⟨thin,unbounded_of_exact hd fun n => ⟨thin n,?_⟩⟩
    rintro ⟨k,rfl⟩; rw [values]; exact mul_ne_zero hc (pow_ne_zero _ ha)

/-- The coefficients on the k+1st repunit are c·a^k, with both c and a nonzero. -/
theorem no_holes_and_values (p r : ℕ) [Fact p.Prime] (hd : 1<p^r) (P : Polynomial (ZMod p))
    (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S) (thin : Thin (p^r) S) (unb : Unbounded S) :
    (∀ n, coeff n S≠0 ↔ ∃ k, n=repunitIndex (p^r) (k+1)) ∧
    ∀ k, coeff (repunitIndex (p^r) (k+1)) S=P.coeff 0*(P.coeff (p^r))^k := by
  obtain ⟨hc,ha,form⟩ := shape p r hd P S hS thin unb
  have ev := congrArg (fun Q : Polynomial (ZMod p) => Q.eval₂ C S) form
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X_pow] at ev
  have vals := (binomial_amplitudes p r hd _ _ S (hS.trans (congrArg (X*·) ev))).1
  refine ⟨fun n => ⟨thin n,?_⟩,vals⟩
  rintro ⟨k,rfl⟩; rw [vals]; exact mul_ne_zero hc (pow_ne_zero _ ha)

#print axioms binomial_amplitudes
#print axioms unbounded_thin_iff_binomial
#print axioms no_holes_and_values
end GovernedDiscovery.PrimeRepunitRigidity
