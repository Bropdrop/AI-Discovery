import ReflectedSquareZero

namespace GovernedDiscovery.ReflectedSquareZero
open PowerSeries GovernedDiscovery.ReflectedSource
variable {R : Type*} [CommRing R]

/-- The derivative of tC(t) has the central binomial coefficients in every characteristic. -/
noncomputable def centralOver (R : Type*) [CommRing R] : PowerSeries R :=
  derivative R (X*catalanOver R)

theorem central_coeff (n : ℕ) :
    coeff n (centralOver R) = (n.centralBinom : R) := by
  rw [centralOver,coeff_derivative,coeff_succ_X_mul,catalanOver_coeff,
    ← succ_mul_catalan_eq_centralBinom]
  push_cast
  ring

theorem central_inverse (R : Type*) [CommRing R] :
    (1-2*X*catalanOver R)*centralOver R=1 := by
  have h : X*catalanOver R = (X*catalanOver R)^2+X := by
    linear_combination X*catalanOver_equation R
  have hd := congrArg (derivative R) h
  rw [map_add,derivative_pow,derivative_X] at hd
  norm_num at hd
  unfold centralOver
  simp
  linear_combination hd

noncomputable def doubleSeries (F : PowerSeries R) := expand 2 (by decide) F

@[simp] theorem coeff_double_even (F : PowerSeries R) (n : ℕ) :
    coeff (2*n) (doubleSeries F)=coeff n F := coeff_expand_mul 2 (by decide) F n

@[simp] theorem coeff_double_odd (F : PowerSeries R) (n : ℕ) :
    coeff (2*n+1) (doubleSeries F)=0 :=
  coeff_expand_of_not_dvd 2 (by decide) F (by omega)

theorem reflected_series {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    (f : ℤ →+* R) (h : (f b)^2=0) :
    map f A = 1+X*doubleSeries (catalanOver R) + C (f b)*
      (X*(X*doubleSeries (catalanOver R)) + X*(doubleSeries (centralOver R)-1)) := by
  let T : PowerSeries R := X*doubleSeries (catalanOver R)
  have ht : T=X*(1+T^2) := by
    have he := congrArg (expand 2 (by decide)) (catalanOver_equation R)
    simp only [map_add,map_one,map_mul,map_pow,expand_X] at he
    dsimp [T,doubleSeries]
    linear_combination X*he
  have hk : (1-2*X*T)*doubleSeries (centralOver R)=1 := by
    have he := congrArg (expand 2 (by decide)) (central_inverse R)
    simp only [map_sub,map_one,map_mul,map_ofNat,expand_X] at he
    dsimp [T,doubleSeries]
    linear_combination he
  exact reflected_first_order hA f h T _ ht hk

/-- Positive even coefficients in the first-order lifting of reflected Catalan. -/
theorem positive_even {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    (f : ℤ →+* R) (h : (f b)^2=0) (n : ℕ) :
    f (coeff (2*n+2) A) = f b*(catalan n : R) := by
  have hv := congrArg (coeff (2*n+1+1)) (reflected_series hA f h)
  simp only [map_add,coeff_one,if_neg (by omega : 2*n+1+1 ≠ 0),coeff_succ_X_mul,
    coeff_map,coeff_C_mul,coeff_double_odd,map_sub,if_neg (by omega : 2*n+1 ≠ 0),
    coeff_double_even,catalanOver_coeff,sub_zero,zero_add,add_zero] at hv
  exact hv

/-- Odd coefficients from degree three, including a central-binomial correction. -/
theorem positive_odd {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    (f : ℤ →+* R) (h : (f b)^2=0) (n : ℕ) :
    f (coeff (2*(n+1)+1) A) = (catalan (n+1) : R)+f b*((n+1).centralBinom : R) := by
  have hv := congrArg (coeff (2*(n+1)+1)) (reflected_series hA f h)
  simp only [map_add,coeff_one,if_neg (by omega : 2*(n+1)+1 ≠ 0),coeff_succ_X_mul,
    coeff_map,coeff_C_mul,coeff_double_even,map_sub,if_neg (by omega : 2*(n+1) ≠ 0),
    sub_zero,catalanOver_coeff,central_coeff,zero_add] at hv
  have hh : coeff (2*(n+1)) (X*doubleSeries (catalanOver R))=0 := by
    rw [show 2*(n+1)=2*n+1+1 by omega,coeff_succ_X_mul,coeff_double_odd]
  simpa only [hh,zero_add] using hv

#print axioms positive_even
#print axioms positive_odd
end GovernedDiscovery.ReflectedSquareZero
