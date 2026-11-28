import LacunaryComposition
import SparseRepunitTail
import Mathlib.Algebra.Field.ZMod
import PointedPolynomialExistence

/-! Degree descent from unbounded positive-repunit support in a prime field. -/

namespace GovernedDiscovery.RepunitDegreeDescent
open PowerSeries GeneralizedParity SparseTail LacunaryComposition

private theorem degree_sequence (d M : ℕ) (hd : 1<d) (f : ℕ → ℕ)
    (hz : f 0=1) (step : ∀ i, d*f (i+1)+1=M+f i) : M=d := by
  let delta (i : ℕ) := (f (i+1) : ℤ) - f i
  have consecutive (i : ℕ) : delta i = (d : ℤ)*delta (i+1) := by
    have a : (d : ℤ)*f (i+1)+1=M+f i := by exact_mod_cast step i
    have b : (d : ℤ)*f (i+2)+1=M+f (i+1) := by exact_mod_cast step (i+1)
    dsimp [delta]
    rw [mul_sub]
    change (f (i+1) : ℤ)-f i=(d : ℤ)*f (i+2)-(d : ℤ)*f (i+1)
    omega
  have power (k : ℕ) : delta 0=(d : ℤ)^k*delta k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = (d : ℤ)^k*((d : ℤ)*delta (k+1)) := ih.trans (congrArg ((d : ℤ)^k*·) (consecutive k))
        _ = _ := by rw [pow_succ,mul_assoc]
  have dd := congrArg Int.natAbs (power (delta 0).natAbs)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at dd
  have zero : (delta 0).natAbs=0 := by
    by_contra hk
    have large := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Dvd.intro _ dd.symm)
    exact (Nat.not_le_of_lt (Nat.lt_pow_self hd)).elim large
  have eq := Int.natAbs_eq_zero.mp zero
  have f1 : f 1=1 := by dsimp [delta] at eq; omega
  have st := step 0
  simpa [hz,f1] using st.symm

private theorem nonconstant_of_unbounded {R : Type*} [CommRing R] (K : Polynomial R)
    (S : PowerSeries R) (u : Unbounded (K.eval₂ C S)) : 0<K.natDegree := by
  by_contra! h
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  obtain ⟨n,hn,ne⟩ := u 0
  apply ne
  rw [hc,Polynomial.eval₂_C,coeff_C_of_ne_zero hn.ne']

/-- One Cartier step turns K(S) into its next sparse tail and relates the precise polynomial degrees. -/
private theorem next_state (p r : ℕ) [Fact p.Prime] (hd : 1<p^r)
    (P K : Polynomial (ZMod p)) (S V : PowerSeries (ZMod p))
    (hS : S=X*P.eval₂ C S) (hV : S=X*expand (p^r) (by omega) V)
    (hv : constantCoeff V ≠ 0) (hp : P≠0) (hk0 : K.coeff 0=0)
    (thin : Thin (p^r) (K.eval₂ C S)) (unb : Unbounded (K.eval₂ C S)) :
    ∃ J : Polynomial (ZMod p), J.coeff 0=0 ∧
      J.eval₂ C S=tail (p^r) (K.eval₂ C S) ∧
      (p^r)*J.natDegree+1=P.natDegree+K.natDegree := by
  let d := p^r
  have dpos : 0<d := by change 0<p^r; omega
  let U := K.eval₂ C S
  let W := tail d U
  let a := coeff 1 U
  let H := P*K.divX
  have U0 : U=X*H.eval₂ C S := by
    have KX : Polynomial.X*K.divX=K := by simpa [hk0] using Polynomial.X_mul_divX_add K
    calc
      U = (Polynomial.X*K.divX).eval₂ C S := congrArg (fun L : Polynomial (ZMod p) => L.eval₂ C S) KX.symm
      _ = S*K.divX.eval₂ C S := by rw [Polynomial.eval₂_mul,Polynomial.eval₂_X]
      _ = (X*P.eval₂ C S)*K.divX.eval₂ C S := congrArg (·*K.divX.eval₂ C S) hS
      _ = _ := by simp [H,Polynomial.eval₂_mul,mul_assoc]
  have e : H.eval₂ C S = expand d dpos.ne' (C a+W) := by
    apply X_mul_injective
    change X*H.eval₂ C S = X*expand d dpos.ne' (C a+W)
    rw [←U0,map_add,expand_C]
    exact decompose hd thin
  have off (n : ℕ) (nd : ¬d∣n) : coeff n (H.eval₂ C S)=0 := by
    rw [e,coeff_expand_of_not_dvd _ _ _ nd]
  let B := Polynomial.contract d H
  have Hshape : Polynomial.expand (ZMod p) d B = H :=
    polynomial_expand_contract d dpos H (polynomial_residues d dpos V S hV hv H off)
  have ex : expand d dpos.ne' (B.eval₂ C S) = expand d dpos.ne' (C a+W) :=
    (eval_expand p r S B).symm.trans ((congrArg (fun L : Polynomial (ZMod p) => L.eval₂ C S) Hshape).trans e)
  have be : B.eval₂ C S=C a+W := by
    ext n
    simpa only [coeff_expand_mul] using congrArg (coeff (d*n)) ex
  let J := B-Polynomial.C a
  have je : J.eval₂ C S = W := by simp [J,Polynomial.eval₂_sub,be]
  have zS : constantCoeff S=0 := by simpa only [map_mul,constantCoeff_X,zero_mul] using congrArg constantCoeff hS
  have J0 := congrArg constantCoeff je
  rw [Polynomial.hom_eval₂,zS,Polynomial.eval₂_at_zero] at J0
  have zw : constantCoeff W=0 := by
    simpa only [coeff_zero_eq_constantCoeff] using coeff_zero_tail d U
  have posK := nonconstant_of_unbounded K S unb
  have divNz : K.divX ≠ 0 := by
    intro z
    have dep := congrArg Polynomial.natDegree (Polynomial.divX_eq_zero_iff.mp z)
    simp only [Polynomial.natDegree_C] at dep
    omega
  have degree := congrArg Polynomial.natDegree Hshape
  rw [Polynomial.natDegree_expand,Polynomial.natDegree_mul hp divNz,
      Polynomial.natDegree_divX_eq_natDegree_tsub_one] at degree
  refine ⟨J, ?_, je, ?_⟩
  · simpa [zw] using J0
  · change d*(B-Polynomial.C a).natDegree+1=_
    rw [Polynomial.natDegree_sub_C,mul_comm,degree]
    omega

/-- Even an unbounded subset of the positive base-p^r repunits forces the degree to be p^r. -/
theorem degree_eq_of_unbounded_thin (p r : ℕ) [Fact p.Prime] (hd : 1<p^r)
    (P : Polynomial (ZMod p)) (S : PowerSeries (ZMod p)) (hS : S=X*P.eval₂ C S)
    (thin : Thin (p^r) S) (unb : Unbounded S) : P.natDegree=p^r := by
  let d := p^r
  let V := C (coeff 1 S)+tail d S
  have hv : S=X*expand d (by change p^r≠0; omega) V := by
    rw [show V=C (coeff 1 S)+tail d S by rfl,map_add,expand_C]
    exact decompose hd thin
  have h0 : constantCoeff S=0 := by simpa using congrArg constantCoeff hS
  have first : coeff 1 S=P.coeff 0 := by
    have e := congrArg (coeff (0+1)) hS
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, Polynomial.hom_eval₂,
        h0, Polynomial.eval₂_at_zero] at e
    simpa using e
  have nz : P.coeff 0 ≠ 0 := by
    intro hz
    have zeroFixed : (0 : PowerSeries (ZMod p))=X*P.eval₂ C 0 := by simp [Polynomial.eval₂_at_zero,hz]
    have z := (PolynomialRigidity.solution_unique P hS).trans (PolynomialRigidity.solution_unique P zeroFixed).symm
    obtain ⟨n,_,nn⟩ := unb 0
    exact nn (by simp [z])
  have vnz : constantCoeff V≠0 := by
    have tailz : constantCoeff (tail d S)=0 := by simpa only [coeff_zero_eq_constantCoeff] using coeff_zero_tail d S
    simpa [V,tailz,first] using nz
  have pnz : P≠0 := fun z => nz (by simp [z])
  let Good (K : Polynomial (ZMod p)) := K.coeff 0=0 ∧ Thin d (K.eval₂ C S) ∧ Unbounded (K.eval₂ C S)
  have advance (K : Polynomial (ZMod p)) (hk : Good K) :
      ∃ J : Polynomial (ZMod p), Good J ∧ d*J.natDegree+1=P.natDegree+K.natDegree := by
    obtain ⟨J,hz,je,hdeg⟩ := next_state p r hd P K S V hS hv vnz pnz hk.1 hk.2.1 hk.2.2
    refine ⟨J,⟨hz,?_,?_⟩,hdeg⟩
    · rw [je]; exact tail_thin hd hk.2.1
    · rw [je]; exact tail_unbounded hd hk.2.1 hk.2.2
  let start : {K // Good K} := ⟨Polynomial.X, by simpa [Good] using And.intro thin unb⟩
  let nxt (K : {K // Good K}) : {K // Good K} :=
    ⟨(advance K.val K.property).choose, (advance K.val K.property).choose_spec.1⟩
  let chain (i : ℕ) := (nxt^[i]) start
  apply degree_sequence d P.natDegree (by exact hd) (fun i => (chain i).val.natDegree)
  · simp [chain,start]
  · intro i
    change d*((nxt^[i+1]) start).val.natDegree+1=P.natDegree+(chain i).val.natDegree
    rw [Function.iterate_succ_apply']
    exact (advance (chain i).val (chain i).property).choose_spec.2

#print axioms degree_eq_of_unbounded_thin

end GovernedDiscovery.RepunitDegreeDescent
