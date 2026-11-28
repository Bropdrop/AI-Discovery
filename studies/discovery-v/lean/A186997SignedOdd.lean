import A186997Resolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! The first signed correction to Bala's odd-index valuation for OEIS A186997. -/

namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

theorem catalan_order_succ (t : ℕ) :
    v₂ (catalan (t+1)) + v₂ (t+2) = v₂ (catalan t) + 1 := by
  have a := cat_val t
  have b := cat_val (t+1)
  have c := ones_succ (t+1)
  rw [show t+1+1=t+2 by omega] at c b
  omega

private theorem catalan_slope (a d : ℕ) :
    v₂ (catalan (a+d)) ≤ v₂ (catalan a) + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := catalan_order_succ (a+d)
    rw [show a+(d+1)=a+d+1 by omega]
    omega

private theorem first_product (A B : PowerSeries ℤ) :
    coeff 1 (A*B) = coeff 0 A*coeff 1 B + coeff 1 A*coeff 0 B := by
  rw [coeff_mul]
  rw [show (1:ℕ)=0+1 by rfl,Finset.Nat.sum_antidiagonal_succ]
  simp

/-- The second coefficient of the even power of the Catalan series. -/
theorem second_catalan_power (k : ℕ) :
    coeff 2 (H^(2*k)) = (k:ℤ)*(2*k+3) := by
  by_cases zero : k=0
  · simp [zero]
  have h := log_derivative_coeff H (2*k) 2 (by decide)
  have oneD : coeff 1 (derivative ℤ H)=4 := by
    rw [coeff_derivative,H_coeff]; norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
  have zeroD : coeff 0 (derivative ℤ H)=1 := by
    rw [coeff_derivative,H_coeff]; norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
  rw [show 2-1=1 from rfl,first_product,H_pow_coeff_zero,H_pow_coeff_one,
    oneD,zeroD] at h
  have cast_sub : (((2*k-1 : ℕ) : ℤ))=2*(k:ℤ)-1 := by
    rw [Int.natCast_sub (by omega)]
    push_cast; rfl
  rw [cast_sub] at h
  push_cast at h
  linarith only [h]

private noncomputable def part (N k : ℕ) : ℤ :=
  (catalan (k-1):ℤ) * coeff N (u^(2*k))

private theorem part_shift (k j : ℕ) :
    part (2*k+j) k = (catalan (k-1):ℤ)*2^j*coeff j (H^(2*k)) := by
  rw [part,coeff_u_pow,mul_assoc]

private def leadingOrder (m : ℕ) := v₂ (catalan m)+2+v₂ (m+1)

private theorem penultimate (m : ℕ) :
    let L := part (2*(m+2)) (m+1)
    (2:ℤ)^(leadingOrder m) ∣ L ∧ ¬(2:ℤ)^(leadingOrder m+1) ∣ L := by
  dsimp only
  rw [show 2*(m+2)=2*(m+1)+2 by omega,part_shift,second_catalan_power]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  let b := (catalan m * 4) * ((m+1)*(2*(m+1)+3))
  have hb : b≠0 := by dsimp [b]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (cat_nz _) (by decide))
                                           (Nat.mul_ne_zero (by omega) (by omega))
  have ord : v₂ b=leadingOrder m := by
    dsimp [b,leadingOrder]
    rw [v_mul _ _ (Nat.mul_ne_zero (cat_nz _) (by decide)) (Nat.mul_ne_zero (by omega) (by omega)),
      v_mul _ _ (cat_nz _) (by decide),v_mul _ _ (by omega) (by omega),
      show v₂ 4=2 from v_pow_two 2,show 2*(m+1)+3=2*(m+2)+1 by omega,v_odd]
    omega
  have id : (catalan m:ℤ)*2^2*((↑m+1)*(2*(↑m+1)+3))=(b:ℤ) := by
    dsimp [b]
  rw [id,int_dvd_pow_iff _ (by exact_mod_cast hb),int_dvd_pow_iff _ (by exact_mod_cast hb),
    Int.natAbs_natCast,ord]
  omega

private theorem earlier (m k : ℕ) (hk : 0<k) (bound : k≤m) :
    (2:ℤ)^(leadingOrder m+1) ∣ part (2*(m+2)) k := by
  let j := 2*(m+2-k)
  have eq : 2*(m+2)=2*k+j := by dsimp [j]; omega
  rw [eq,part_shift]
  apply dvd_mul_of_dvd_left
  have c : (2:ℤ)^v₂ (catalan (k-1)) ∣ (catalan (k-1):ℤ) := by
    rw [int_dvd_pow_iff _ (by exact_mod_cast cat_nz _),Int.natAbs_natCast]
  have prod := mul_dvd_mul c (dvd_refl ((2:ℤ)^j))
  rw [← pow_add] at prod
  apply dvd_trans (pow_dvd_pow _ ?_) prod
  have step := catalan_order_succ (m-1)
  have slope := catalan_slope (k-1) (m-k)
  rw [show k-1+(m-k)=m-1 by omega] at slope
  rw [show m-1+1=m by omega,show m-1+2=m+1 by omega] at step
  dsimp [j,leadingOrder]
  omega

private theorem raw_bound (m : ℕ) :
    (2:ℤ)^(leadingOrder m+1) ∣ coeff (2*(m+2)) u := by
  rw [coeff_u _ (by omega)]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  unfold leadingOrder
  cases m with
  | zero => norm_num [catalan_zero,v₂]
  | succ m =>
    have step := catalan_order_succ m
    have slope := catalan_slope 0 m
    rw [Nat.zero_add,show v₂ (catalan 0)=0 by simp [v₂]] at slope
    change v₂ (catalan (m+1))+2+v₂ (m+2)+1≤_
    omega

/-- End-to-end signed Catalan correction for all odd indices at least three.
The explicit nonzero condition disambiguates Mathlib's total factorization. -/
theorem source_signed_odd (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4) (m : ℕ) :
    let z := coeff (2*m+3) A + (catalan (m+1):ℤ)
    z≠0 ∧ v₂ z.natAbs =
      v₂ (catalan (m+1))+1+v₂ (m+2)+v₂ (m+1) := by
  dsimp only
  rw [series_unique A source,← coeff_succ_X_mul]
  let N := 2*(m+2)
  let S := Finset.Icc 1 (m+2)
  change coeff N (X*series)+(catalan (m+1):ℤ) ≠ 0 ∧
    v₂ (coeff N (X*series)+(catalan (m+1):ℤ)).natAbs=_
  have dec : coeff N (X*series) = coeff N u - ∑ k ∈ S, part N k := by
    unfold S N part
    rw [coeff_decomposition,show 2*(m+2)/2=m+2 by omega]
  have topmem : m+2∈S := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have nextmem : m+1∈S.erase (m+2) :=
    Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have top : part N (m+2)=(catalan (m+1):ℤ) := by
    simpa [N,H_pow_coeff_zero] using part_shift (m+2) 0
  let R := (S.erase (m+2)).erase (m+1)
  have correction : coeff N (X*series)+(catalan (m+1):ℤ)=
      coeff N u-(part N (m+1)+∑ k ∈ R,part N k) := by
    rw [dec,←Finset.add_sum_erase S (part N) topmem,top,
      ←Finset.add_sum_erase (S.erase (m+2)) (part N) nextmem]
    unfold R; ring
  have tail (k) (hk : k∈R) : (2:ℤ)^(leadingOrder m+1) ∣ part N k := by
    obtain ⟨below1,inside1⟩ := Finset.mem_erase.mp hk
    obtain ⟨below2,inside2⟩ := Finset.mem_erase.mp inside1
    have range := Finset.mem_Icc.mp inside2
    exact earlier m k range.1 (by omega)
  have lead := penultimate m
  obtain ⟨dvd,ndvd⟩ := exact_two_adic_dominance (leadingOrder m) (coeff N u)
    (part N (m+1)) R (part N) (raw_bound m) lead.1 lead.2 tail
  rw [correction]
  refine ⟨fun z => ndvd (z ▸ dvd_zero _),?_⟩
  trans leadingOrder m
  · exact exact_dvd_valuation _ _ dvd ndvd
  unfold leadingOrder
  have step := catalan_order_succ m
  omega

/-- The algebraic equation determines an actual unique series; the signed
correction theorem therefore gives each of its infinitely many odd indices. -/
theorem source_signed_odd_nonvacuous :
    ∃! A : PowerSeries ℤ, (A=1+X*A^3+X^2*A^4) ∧ ∀ m : ℕ,
      let z := coeff (2*m+3) A + (catalan (m+1):ℤ)
      z≠0 ∧ v₂ z.natAbs = v₂ (catalan (m+1))+1+v₂ (m+2)+v₂ (m+1) :=
  ⟨series,⟨series_eq,source_signed_odd series series_eq⟩,fun A h => series_unique A h.1⟩

#print axioms second_catalan_power
#print axioms source_signed_odd
#print axioms source_signed_odd_nonvacuous
end GovernedDiscovery.A186997.Signed
