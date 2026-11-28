import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-! Integral generating function and finite Catalan coefficient expansion for A186997. -/

namespace GovernedDiscovery.A186997

open PowerSeries

/-- The conventional integer-coefficient Catalan generating function. -/
noncomputable def H : PowerSeries ℤ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

@[simp] theorem H_coeff (n : ℕ) : coeff n H = (catalan n : ℤ) := by simp [H]

@[simp] theorem H_constant : constantCoeff H=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,H_coeff,catalan_zero,Nat.cast_one]

@[simp] theorem H_one : coeff 1 H=1 := by rw [H_coeff,catalan_one,Nat.cast_one]

theorem H_pow_coeff_zero (m : ℕ) : coeff 0 (H^m)=1 := by
  rw [coeff_zero_eq_constantCoeff_apply,map_pow,H_constant,one_pow]

theorem H_pow_coeff_one (m : ℕ) : coeff 1 (H^m)=(m:ℤ) := by
  rw [coeff_one_pow,H_one,H_constant,one_pow,mul_one,mul_one]

theorem H_eq : H = 1+X*H^2 := by
  have eq := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one.symm
  simpa only [map_add,map_mul,map_pow,map_one,map_X,add_comm,mul_comm,H] using eq

noncomputable def u : PowerSeries ℤ := X * rescale (2:ℤ) H
noncomputable def v : PowerSeries ℤ := u^2 * PowerSeries.subst (u^2) H
noncomputable def f : PowerSeries ℤ := u-v

/-- The series A, obtained by shifting the zero-constant series f down by one degree. -/
noncomputable def series : PowerSeries ℤ := PowerSeries.mk fun n => coeff (n+1) f

private theorem u_substitutable : HasSubst (u^2) :=
  HasSubst.of_constantCoeff_zero' (by simp [u])

theorem u_eq : u=X+2*u^2 := by
  have eq := congrArg (rescale (2:ℤ)) H_eq
  rw [map_add,map_one,map_mul,map_pow,rescale_X,map_ofNat] at eq
  calc
    u = X*(1+2*X*(rescale (2:ℤ) H)^2) := congrArg (X*·) eq
    _ = _ := by unfold u; ring

theorem v_eq : v=u^2+v^2 := by
  let W : PowerSeries ℤ := PowerSeries.subst (u^2) H
  have eq : W=1+u^2*W^2 := by
    change subst (u^2) H = _
    have mapEq := congrArg (substAlgHom (R:=ℤ) u_substitutable) H_eq
    simpa only [map_add,map_one,map_mul,map_pow,substAlgHom_X,coe_substAlgHom] using mapEq
  change u^2*W=u^2+(u^2*W)^2
  calc
    _ = u^2*(1+u^2*W^2) := congrArg (u^2*·) eq
    _ = _ := by ring

theorem f_quadratic : f^2+(1-2*u)*f=X := by
  unfold f
  linear_combination u_eq - v_eq

theorem f_quartic : X*f=X^2+f^3+f^4 := by
  have hlin : f^2+f-X=2*u*f := by linear_combination f_quadratic
  have hU : X=u-2*u^2 := by linear_combination -u_eq
  calc
    _ = X^2+f^3+f^4-((f^2+f-X)^2-f*(f^2+f-X)+2*X*f^2) := by ring
    _ = _ := by rw [hlin,hU]; ring

theorem X_mul_series : X*series=f := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp [f,u,v,coeff_zero_eq_constantCoeff_apply]
  · rw [coeff_succ_X_mul,series,coeff_mk]

/-- The defining generating equation as published by OEIS. -/
theorem series_eq : series=1+X*series^3+X^2*series^4 := by
  apply X_pow_mul_cancel (k:=2)
  calc
    X^2*series = X*f := by rw [← X_mul_series]; ring
    _ = X^2+f^3+f^4 := f_quartic
    _ = _ := by rw [← X_mul_series]; ring

/-- The defining equation has exactly one solution over the integers. -/
theorem series_unique (A : PowerSeries ℤ) (eq : A=1+X*A^3+X^2*A^4) : A=series := by
  let B := series
  let T : PowerSeries ℤ :=
    1-X*(A^2+A*B+B^2)-X^2*(A^3+A^2*B+A*B^2+B^3)
  have h0 : constantCoeff T=1 := by simp [T]
  have hn : T≠0 := fun hz => by simp [hz] at h0
  have hd : (A-B)*T=0 := by
    calc
      _ = (A-(1+X*A^3+X^2*A^4))-(B-(1+X*B^3+X^2*B^4)) := by unfold T; ring
      _ = _ := by rw [←eq, show 1+X*B^3+X^2*B^4=B from series_eq.symm]; simp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hn)

theorem coeff_u (N : ℕ) (pos : 0<N) :
    coeff N u = (2:ℤ)^(N-1)*(catalan (N-1):ℤ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [u,coeff_succ_X_mul]

/-- After removing the initial m factors of X, rescaling contributes 2^j. -/
theorem coeff_u_pow (m j : ℕ) :
    coeff (m+j) (u^m) = (2:ℤ)^j*coeff j (H^m) := by
  rw [u,mul_pow,Nat.add_comm,coeff_X_pow_mul,← map_pow,coeff_rescale]

private theorem coeff_u_pow_zero {m N : ℕ} (hm : N<m) : coeff N (u^m)=0 := by
  rw [u,mul_pow,coeff_X_pow_mul',if_neg (Nat.not_le_of_lt hm)]

private theorem coeff_v (N : ℕ) : coeff N v =
    ∑ k ∈ Finset.Icc 1 (N/2), (catalan (k-1):ℤ)*coeff N (u^(2*k)) := by
  have subst_v : v=PowerSeries.subst (u^2) (X*H) := by
    rw [v,subst_mul u_substitutable,subst_X u_substitutable]
  rw [subst_v,coeff_subst' u_substitutable]
  rw [finsum_eq_sum_of_support_subset _ (s:=Finset.Icc 1 (N/2))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkpos : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
    simp [coeff_succ_X_mul, pow_mul]
  · intro k hk
    change coeff k (X*H) • coeff N ((u^2)^k) ≠ 0 at hk
    change k ∈ Finset.Icc 1 (N/2)
    rw [Finset.mem_Icc]
    constructor
    · by_contra h
      have hz : k=0 := by omega
      simp [hz,coeff_zero_X_mul] at hk
    · by_contra h
      have tooBig : N<2*k := by omega
      rw [← pow_mul,coeff_u_pow_zero tooBig,smul_zero] at hk
      exact hk rfl

/-- Finite decomposition of each coefficient of x A. -/
theorem coeff_decomposition (N : ℕ) : coeff N (X*series) = coeff N u -
    ∑ k ∈ Finset.Icc 1 (N/2), (catalan (k-1):ℤ)*coeff N (u^(2*k)) := by
  rw [X_mul_series,f,map_sub,coeff_v]

#print axioms series_eq
#print axioms series_unique
#print axioms coeff_u
#print axioms coeff_u_pow
#print axioms coeff_decomposition

end GovernedDiscovery.A186997
