import A186997Ballot
import A186997SignedEven

/-! Exact cancellation of the first two residual summands at odd half-indices. -/
namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

theorem fifth_catalan_power (k : ℕ) :
    15*coeff 5 (H^(2*k)) =
      (k:ℤ)*(k+3)*(k+4)*(2*k+7)*(2*k+9) := by
  let n := 2*k+9
  have c := catalan_power_marked (2*k) 4
  rw [show 2*4+2*k+1=n by dsimp [n]; omega] at c
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_mul, Int.reduceAdd] at c
  have b := Nat.descFactorial_eq_factorial_mul_choose n 4
  rw [show n.descFactorial 4 = (n-3)*(n-2)*(n-1)*n by
    simp [Nat.descFactorial_succ,mul_assoc]] at b
  norm_num [Nat.factorial] at b
  rw [show n-3=2*k+6 by dsimp [n];omega,
    show n-2=2*k+7 by dsimp [n];omega,
    show n-1=2*k+8 by dsimp [n]] at b
  have b' := congrArg (fun z : ℕ => (z:ℤ)) b
  push_cast at b'
  have ncast : (n:ℤ)=2*(k:ℤ)+9 := by dsimp [n]
  rw [ncast] at b'
  apply mul_left_cancel₀ (a:=(4:ℤ)) (by decide)
  linear_combination 12*c-(k:ℤ)*b'

private theorem cat_step (n : ℕ) :
    ((n:ℤ)+2)*(catalan (n+1):ℤ)=2*(2*n+1)*(catalan n:ℤ) := by
  have b:=Nat.succ_mul_centralBinom_succ n
  rw [←succ_mul_catalan_eq_centralBinom,←succ_mul_catalan_eq_centralBinom] at b
  have b' := congrArg (fun z : ℕ => (z:ℤ)) b
  push_cast at b'
  apply mul_left_cancel₀ (a:=((n:ℤ)+1)) (by positivity)
  linear_combination b'

/-- The actual summand in the coefficient of x*A, indexed from the lower endpoint. -/
noncomputable def pairTerm (N k : ℕ) : ℤ :=
  (catalan (k-1):ℤ)*coeff N (u^(2*k))

private theorem pair_shift (k j : ℕ) :
    pairTerm (2*k+j) k=(catalan (k-1):ℤ)*2^j*coeff j (H^(2*k)) := by
  rw [pairTerm,coeff_u_pow,mul_assoc]

/-- The full tied sum with its odd denominator cleared. Write h=n+3. -/
theorem pair_identity (n : ℕ) :
    15*(pairTerm (2*(n+3)+1) (n+2)+pairTerm (2*(n+3)+1) (n+1)) =
      32*(catalan n:ℤ)*(n+4)*(2*n+9)*(2*n^3+23*n^2+86*n+60) := by
  have top : pairTerm (2*(n+3)+1) (n+2)=
      (catalan (n+1):ℤ)*2^3*coeff 3 (H^(2*(n+2))) := by
    rw [show 2*(n+3)+1=2*(n+2)+3 by omega,pair_shift];rfl
  have next : pairTerm (2*(n+3)+1) (n+1)=
      (catalan n:ℤ)*2^5*coeff 5 (H^(2*(n+1))) := by
    rw [show 2*(n+3)+1=2*(n+1)+5 by omega,pair_shift];rfl
  rw [top,next]
  have a:=third_catalan_power (n+2)
  have b:=fifth_catalan_power (n+1)
  push_cast at a b
  linear_combination
    40*(catalan (n+1):ℤ)*a + 32*(catalan n:ℤ)*b +
    80*((n:ℤ)+4)*(2*n+9)*cat_step n

private def cubic (n : ℕ) : ℕ := 2*n^3+23*n^2+86*n+60

private theorem cubic_val (n : ℕ) (he : n%2=0) : v₂ (cubic n)=2 := by
  obtain ⟨t,ht|ht⟩ : ∃ t, n=4*t ∨ n=4*t+2 := ⟨n/4,by omega⟩
  · rw [ht,show cubic (4*t) = 4*(2*(16*t^3+46*t^2+43*t+7)+1) by unfold cubic; ring]
    rw [v_mul _ _ (by decide) (by omega),v_odd,show v₂ 4=2 from v_pow_two 2]
  · rw [ht,show cubic (4*t+2) = 4*(2*(16*t^3+70*t^2+101*t+42)+1) by unfold cubic; ring]
    rw [v_mul _ _ (by decide) (by omega),v_odd,show v₂ 4=2 from v_pow_two 2]

/-- The two tied summands taken together, including the two extra bits from cancellation. -/
theorem source_tied_order (h : ℕ) (hh : 5≤h) (oddh : h%2=1) :
    let z := pairTerm (2*h+1) (h-1) + pairTerm (2*h+1) (h-2)
    z≠0 ∧ v₂ z.natAbs = 2+ones (h-1)+3+v₂ (h-1)+v₂ (h+1) := by
  dsimp only
  let n:=h-3
  have e := pair_identity n
  rw [show n+3=h by dsimp [n];omega,show n+2=h-1 by dsimp [n];omega,
      show n+1=h-2 by dsimp [n];omega] at e
  let z := pairTerm (2*h+1) (h-1) + pairTerm (2*h+1) (h-2)
  let w := 32*catalan n*(n+4)*(2*n+9)*cubic n
  have ew : (15:ℤ)*z = (w:ℤ) := by
    dsimp [w,cubic,z]; exact e
  have cn := cat_nz n
  have cu : cubic n≠0 := by unfold cubic; omega
  have first : 32*catalan n≠0 := Nat.mul_ne_zero (by decide) cn
  have sec : 32*catalan n*(n+4)≠0 := Nat.mul_ne_zero first (by omega)
  have third : 32*catalan n*(n+4)*(2*n+9)≠0 := Nat.mul_ne_zero sec (by omega)
  have non : w≠0 := Nat.mul_ne_zero third cu
  have nz : z≠0 := by
    intro zero
    rw [zero,mul_zero] at ew
    exact non (by exact_mod_cast ew.symm)
  refine ⟨nz,?_⟩
  change v₂ z.natAbs=_
  have v := congrArg (fun a : ℤ => v₂ a.natAbs) ew
  change v₂ ((15:ℤ)*z).natAbs = v₂ (w:ℤ).natAbs at v
  rw [Int.natAbs_mul,Int.natAbs_natCast,v_mul _ _ (by decide) (Int.natAbs_ne_zero.mpr nz),
    show v₂ (15:ℤ).natAbs=0 from v_odd 7,zero_add] at v
  rw [v]
  dsimp only [w]
  rw [v_mul _ _ third cu, v_mul _ _ sec (by omega), v_mul _ _ first (by omega),
    v_mul _ _ (by decide) cn,show v₂ 32=5 from v_pow_two 5,
    show 2*n+9=2*(n+4)+1 by omega,v_odd,cubic_val n (by dsimp [n];omega),
    show n+4=h+1 by dsimp [n];omega]
  have a:=cat_val n
  have b:=ones_succ (h-2)
  rw [show n+1=h-2 by dsimp [n];omega] at a
  rw [show h-2+1=h-1 by omega] at b
  omega

#print axioms fifth_catalan_power
#print axioms pair_identity
#print axioms source_tied_order
end GovernedDiscovery.A186997.Signed
