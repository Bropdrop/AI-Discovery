import A186997SignedEven
import A186997Ballot

/-! Factorial bounds for the residual odd-degree branch of the signed correction. -/
namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

private theorem fac_step (n : ℕ) : v₂ (n+1).factorial = v₂ (n.factorial)+v₂ (n+1) := by
  rw [Nat.factorial_succ, v_mul _ _ (by omega) (Nat.factorial_ne_zero n)]
  omega

private theorem fac_mono {a b : ℕ} (le : a≤b) : v₂ a.factorial≤v₂ b.factorial := by
  induction b,le using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [fac_step];omega

private theorem lower_factorials (h k l : ℕ) (hk : 0<k) (hl : 3≤l) (eq : k+l=h) :
    v₂ (k-1).factorial+v₂ (h-1)+v₂ (h-3)≤v₂ (h-1).factorial ∧
    v₂ h.factorial+v₂ (h+1)+v₂ (h+3)≤v₂ (h+l).factorial := by
  have small:=fac_mono (show k-1≤h-4 by omega)
  have big:=fac_mono (show h+3≤h+l by omega)
  have a:=fac_step (h-4)
  have b:=fac_step (h-3)
  have c:=fac_step (h-2)
  rw [show h-4+1=h-3 by omega] at a
  rw [show h-3+1=h-2 by omega] at b
  rw [show h-2+1=h-1 by omega] at c
  have x:=fac_step h
  have y:=fac_step (h+1)
  have z:=fac_step (h+2)
  rw [show h+1+1=h+2 by omega] at y
  rw [show h+2+1=h+3 by omega] at z
  omega

private theorem double_choose_order (h l : ℕ) :
    v₂ ((2*(h+l)+1).choose (2*l))=v₂ ((h+l).choose l) := by
  have a:=choose_add (2*h+1) (2*l)
  rw [show 2*h+1+2*l=2*(h+l)+1 by omega,ones_double_plus_one,ones_double_plus_one,ones_double] at a
  have b:=choose_add h l
  omega

private theorem odd_neighbors (h : ℕ) (hh : 5≤h) (odd : h%2=1) :
    3≤v₂ (h-3)+v₂ (h+3) := by
  have a : 1≤v₂ (h-3) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h-3≠0)).mp
    (by change 2∣h-3;omega)
  have b : 1≤v₂ (h+3) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+3≠0)).mp
    (by change 2∣h+3;omega)
  by_cases d : 4∣h-3
  · have e : 2≤v₂ (h-3) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h-3≠0)).mp d
    omega
  · have e : 2≤v₂ (h+3) := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : h+3≠0)).mp
      (by change 4∣h+3;omega)
    omega

/-- The universal odd-degree tail comparison, before substituting the
actual coefficient z by the Catalan ballot identity. -/
theorem long_tail_bound (h k l : ℕ) (hh : 5≤h) (odd : h%2=1) (hk : 0<k)
    (hl : 3≤l) (eq : k+l=h) (z : ℤ)
    (marked : ((2*l+1:ℕ):ℤ)*z=((2*k*((2*(h+l)+1).choose (2*l)):ℕ):ℤ)) :
    (2:ℤ)^(2+ones (h-1)+4+v₂ (h-1)+v₂ (h+1)) ∣
      (catalan (k-1):ℤ)*2^(2*l+1)*z := by
  have cz : (2*(h+l)+1).choose (2*l)≠0 := (Nat.choose_pos (by omega)).ne'
  have n : 2*k*((2*(h+l)+1).choose (2*l))≠0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hk.ne') cz
  have hz : z≠0 := by
    intro e
    rw [e,mul_zero] at marked
    exact n (by exact_mod_cast marked.symm)
  have a:=congrArg (fun a : ℤ => v₂ a.natAbs) marked
  change v₂ (((2*l+1:ℕ):ℤ)*z).natAbs = v₂ ((↑(2*k*((2*(h+l)+1).choose (2*l))):ℤ)).natAbs at a
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    v_mul _ _ (by omega) (Int.natAbs_ne_zero.mpr hz),v_odd,v_mul _ _ (Nat.mul_ne_zero (by decide) hk.ne') cz,
    v_mul _ _ (by decide) hk.ne',show v₂ 2=1 from Nat.prime_two.factorization_self,
    double_choose_order] at a
  have cat:=cat_val (k-1)
  have carry:=ones_succ (k-1)
  rw [show k-1+1=k by omega] at cat carry
  have bin:=choose_add h l
  have fgh:=v_factorial (h+l)
  have fg:=v_factorial h
  have fl:=v_factorial l
  have fh:=v_factorial (h-1)
  have fk:=v_factorial (k-1)
  have sf:=cat_val (l-1)
  rw [show l-1+1=l by omega] at sf
  obtain ⟨lhs,rhs⟩:=lower_factorials h k l hk hl eq
  have par:=odd_neighbors h hh odd
  have cnz : (catalan (k-1):ℤ)≠0 := by exact_mod_cast cat_nz (k-1)
  rw [int_dvd_pow_iff _ (mul_ne_zero (mul_ne_zero cnz (by positivity)) hz),
    Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
  change _ ≤ v₂ (catalan (k-1)*2^(2*l+1)*z.natAbs)
  rw [v_mul _ _ (Nat.mul_ne_zero (cat_nz _) (by positivity)) (Int.natAbs_ne_zero.mpr hz),
    v_mul _ _ (cat_nz _) (by positivity),v_pow_two]
  omega
/-- Direct source summand, including all the Catalan series coefficients.
No a priori tail bound on its coefficient is required. -/
theorem source_long_tail (h k l : ℕ) (hh : 5≤h) (odd : h%2=1) (hk : 0<k)
    (hl : 3≤l) (eq : k+l=h) :
    (2:ℤ)^(2+ones (h-1)+4+v₂ (h-1)+v₂ (h+1)) ∣
      (catalan (k-1):ℤ)*coeff (2*h+1) (u^(2*k)) := by
  rw [show 2*h+1=2*k+(2*l+1) by omega,coeff_u_pow,←mul_assoc]
  apply long_tail_bound h k l hh odd hk hl eq
  have bal:=catalan_power_marked (2*k) (2*l)
  rw [show 2*(2*l)+2*k+1=2*(h+l)+1 by omega] at bal
  push_cast at bal ⊢
  exact bal

private theorem val_half (b : ℕ) : v₂ (2*(b+1))≤b+1 := by
  rw [v_mul _ _ (by decide) (by omega),show v₂ 2=1 from Nat.prime_two.factorization_self]
  have a:=ones_succ b
  have c:=cat_val b
  have low:=Nat.digit_sum_le 2 b
  change ones b≤b at low
  omega

/-- The raw rescaled Catalan term is above the paired order, including
h=5 where the difference in exponents is already strict. -/
theorem raw_pair_high (h : ℕ) (hh : 5≤h) (odd : h%2=1) :
    (2:ℤ)^(2+ones (h-1)+4+v₂ (h-1)+v₂ (h+1))∣coeff (2*h+1) u := by
  rw [coeff_u _ (by omega),Nat.add_sub_cancel]
  have c : (catalan (2*h):ℤ)≠0 := by exact_mod_cast cat_nz _
  rw [int_dvd_pow_iff _ (mul_ne_zero (by positivity) c),Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  change _ ≤ v₂ (2^(2*h)*catalan (2*h))
  rw [v_mul _ _ (by positivity) (cat_nz _),v_pow_two]
  have hcat:=cat_val (2*h)
  rw [ones_double_plus_one] at hcat
  have hs:=ones_succ (h-1)
  rw [show h-1+1=h by omega] at hs
  have od:=v_odd (h/2)
  rw [show 2*(h/2)+1=h by omega] at od
  have a:=val_half (h/2-1)
  rw [show 2*(h/2-1+1)=h-1 by omega] at a
  have b:=val_half (h/2)
  rw [show 2*(h/2+1)=h+1 by omega] at b
  omega

#print axioms long_tail_bound
#print axioms source_long_tail
#print axioms raw_pair_high
end GovernedDiscovery.A186997.Signed
