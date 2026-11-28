import A186997Arithmetic
import A186997Ballot

/-! Valuations along the individual Catalan correction terms for OEIS A186997. -/
namespace GovernedDiscovery.A186997.TailOrders
open PowerSeries GovernedDiscovery.Hanna

/-- The k-th Catalan summand in the coefficient of degree N of x A. -/
noncomputable def term (N k : ℕ) : ℤ := (catalan (k-1):ℤ)*coeff N (u^(2*k))

private theorem shift (k j : ℕ) :
    term (2*k+j) k=(catalan (k-1):ℤ)*(2:ℤ)^j*coeff j (H^(2*k)) := by
  rw [term,coeff_u_pow,mul_assoc]

private theorem coeff_power_nz (k j : ℕ) (hk : 0<k) : coeff j (H^(2*k)) ≠ 0 := by
  have b := Signed.catalan_power_ballot (2*k) j
  intro z
  rw [z,mul_zero] at b
  have n : (2*j+2*k).choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
  exact (mul_ne_zero (by exact_mod_cast (show 2*k≠0 by omega))
    (by exact_mod_cast n) : (↑(2*k:ℕ):ℤ)*↑((2*j+2*k).choose j)≠0) b.symm

theorem term_ne_zero (k j : ℕ) (hk : 0<k) : term (2*k+j) k≠0 := by
  rw [shift]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast cat_nz (k-1)) (by positivity))
    (coeff_power_nz k j hk)

/-- Exact binary order of every actual summand. Written additively to avoid
truncated subtraction in natural numbers. -/
theorem term_order (k j : ℕ) (hk : 0<k) :
    v₂ (term (2*k+j) k).natAbs + ones (k+j-1)+1 =
      ones (k-1)+j+ones j+ones (2*k+j) := by
  have hz := coeff_power_nz k j hk
  have b := Signed.catalan_power_ballot (2*k) j
  rw [show 2*j+2*k=2*(k+j) by omega] at b
  have nz : (2*(k+j)).choose j≠0 := (Nat.choose_pos (by omega)).ne'
  have a := congrArg (fun z : ℤ => v₂ z.natAbs) b
  change v₂ ((↑(2*(k+j):ℕ):ℤ)*_).natAbs =
    v₂ ((↑(2*k:ℕ):ℤ)*(↑((2*(k+j)).choose j):ℤ)).natAbs at a
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at a
  rw [v_mul _ _ (by omega) (Int.natAbs_ne_zero.mpr hz),
    v_mul _ _ (by omega) nz,v_mul _ _ (by decide) (by omega),
    v_mul _ _ (by decide) hk.ne'] at a
  have bin := choose_add (2*k+j) j
  rw [show 2*k+j+j=2*(k+j) by omega,ones_double] at bin
  have c := cat_val (k-1)
  have d := ones_succ (k-1)
  have e := ones_succ (k+j-1)
  rw [show k-1+1=k by omega] at c d
  rw [show k+j-1+1=k+j by omega] at e
  rw [shift,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  change v₂ (catalan (k-1)*2^j*(coeff j (H^(2*k))).natAbs) + _ + 1 = _
  rw [v_mul _ _ (Nat.mul_ne_zero (cat_nz _) (by positivity)) (Int.natAbs_ne_zero.mpr hz),
    v_mul _ _ (cat_nz _) (by positivity),v_pow_two]
  omega

/-- Index i counts backwards from the k=h term of total degree N=2h+r. -/
noncomputable def orderAt (h r i : ℕ) : ℕ := v₂ (term (2*h+r) (h-i)).natAbs

theorem order_digits (h r i : ℕ) (hi : i<h) :
    orderAt h r i + ones (h+i+r-1)+1 =
      ones (h-i-1)+(2*i+r)+ones (2*i+r)+ones (2*h+r) := by
  have e := term_order (h-i) (2*i+r) (by omega)
  rw [show 2*(h-i)+(2*i+r)=2*h+r by omega,
    show h-i+(2*i+r)-1=h+i+r-1 by omega] at e
  exact e

private theorem digit_parity (i r : ℕ) (hr : r≤1) : ones (2*i+r)=ones i+r := by
  rcases (show r=0 ∨ r=1 by omega) with b|b
  · simp [b,ones_double]
  · simp [b,ones_double_plus_one]

/-- The order minus the binary digit sum is nondecreasing. Each increment
is exactly the sum of the orders of two explicitly specified neighbors. -/
theorem adjacent (h r i : ℕ) (hr : r≤1) (hi : i+1<h) :
    orderAt h r (i+1)+ones i =
      orderAt h r i+ones (i+1)+v₂ (h-i-1)+v₂ (h+i+r) := by
  have a := order_digits h r i (by omega)
  have b := order_digits h r (i+1) hi
  rw [digit_parity _ _ hr] at a b
  have lo := ones_succ (h-i-2)
  have up := ones_succ (h+i+r-1)
  rw [show h-i-2+1=h-i-1 by omega] at lo
  rw [show h+i+r-1+1=h+i+r by omega] at up
  rw [show h+(i+1)+r-1=h+i+r by omega,show h-(i+1)-1=h-i-2 by omega] at b
  omega

#print axioms term_order
#print axioms adjacent
end GovernedDiscovery.A186997.TailOrders
