import A186997SignedOdd

/-! The signed even-index correction when the sequence index is a positive multiple of four. -/
namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

private theorem second_product (A B : PowerSeries ℤ) :
    coeff 2 (A*B)=coeff 0 A*coeff 2 B+coeff 1 A*coeff 1 B+coeff 2 A*coeff 0 B := by
  rw [coeff_mul,show (2:ℕ)=0+1+1 by rfl,Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ]
  simp [add_assoc]

/-- The cubic coefficient, stated without division. -/
theorem third_catalan_power (k : ℕ) :
    3*coeff 3 (H^(2*k))=2*(k:ℤ)*(k+2)*(2*k+5) := by
  by_cases zero : k=0
  · simp [zero]
  let B := H^(2*k-1)
  have h0 : coeff 0 B=1 := H_pow_coeff_zero _
  have h1 : coeff 1 B=2*(k:ℤ)-1 := by
    dsimp only [B]
    rw [H_pow_coeff_one,Int.natCast_sub (by omega)]
    push_cast; rfl
  have h2 := second_product B H
  have pow_id : B*H=H^(2*k) := by
    dsimp only [B]
    rw [←pow_succ,show 2*k-1+1=2*k by omega]
  rw [pow_id,second_catalan_power,h0,h1,H_coeff,H_coeff,H_coeff] at h2
  norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose] at h2
  have h := log_derivative_coeff H (2*k) 3 (by decide)
  change 3*coeff 3 (H^(2*k))=(↑(2*k):ℤ)*coeff 2 (B*derivative ℤ H) at h
  rw [second_product,h0,h1] at h
  simp only [coeff_derivative,H_coeff] at h
  norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose] at h
  rw [h]
  linear_combination -2*(k:ℤ)*h2

private theorem int_order_mul {a b : ℤ} (ha : a≠0) (hb : b≠0) :
    v₂ (a*b).natAbs = v₂ a.natAbs+v₂ b.natAbs := by
  rw [Int.natAbs_mul,v_mul _ _ (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]

private theorem cubic_odd (m : ℕ) :
    let z := coeff 3 (H^(2*(2*m+1)))
    z≠0 ∧ v₂ z.natAbs=1 := by
  dsimp only
  let k:=2*m+1
  let z:=coeff 3 (H^(2*k))
  have e : 3*z=((2*k*(k+2)*(2*k+5):ℕ):ℤ) := by
    exact_mod_cast third_catalan_power k
  have hk : k≠0 := by dsimp [k];omega
  have n : 2*k*(k+2)*(2*k+5)≠0 := Nat.mul_ne_zero
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hk) (by omega)) (by omega)
  have hz : z≠0 := by
    intro eq
    rw [eq,mul_zero] at e
    exact n (by exact_mod_cast e.symm)
  refine ⟨hz,?_⟩
  have v := congrArg (fun a : ℤ => v₂ a.natAbs) e
  change v₂ ((3:ℤ)*z).natAbs = v₂ ((↑(2*k*(k+2)*(2*k+5)):ℤ)).natAbs at v
  rw [int_order_mul (by decide) hz,Int.natAbs_natCast,
    v_mul _ _ (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) hk) (by omega)) (by omega),
    v_mul _ _ (Nat.mul_ne_zero (by decide) hk) (by omega), v_mul _ _ (by decide) hk,
    show v₂ 2=1 from Nat.prime_two.factorization_self,
    show v₂ (3:ℤ).natAbs=0 from v_odd 1,show v₂ k=0 from v_odd m,
    show k+2=2*(m+1)+1 by dsimp [k];omega, v_odd,
    show 2*k+5=2*(k+2)+1 by omega,v_odd] at v
  change v₂ z.natAbs=1
  omega

private theorem weighted_odd (k l : ℕ) (hk : k≠0) (z : ℤ) (hz : z≠0)
    (dvd : ((2*k:ℕ):ℤ) ∣ ((2*l+1:ℕ):ℤ)*z) : 1+v₂ k ≤ v₂ z.natAbs := by
  have d := Int.natAbs_dvd_natAbs.mpr dvd
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at d
  have pos : (2*l+1)*z.natAbs≠0 := Nat.mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hz)
  have ord := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by decide) hk) pos).mpr d
  have w:=ord 2
  change v₂ (2*k) ≤ v₂ ((2*l+1)*z.natAbs) at w
  rw [v_mul _ _ (by decide) hk,show v₂ 2=1 from Nat.prime_two.factorization_self,
    v_mul _ _ (by omega) (Int.natAbs_ne_zero.mpr hz),v_odd] at w
  omega

private noncomputable def summand (N k : ℕ) : ℤ :=
  (catalan (k-1):ℤ)*coeff N (u^(2*k))

private theorem shifted (k j : ℕ) :
    summand (2*k+j) k = (catalan (k-1):ℤ)*2^j*coeff j (H^(2*k)) := by
  rw [summand,coeff_u_pow,mul_assoc]

private theorem scaled_order (k j : ℕ) (z : ℤ) (hz : z≠0) :
    v₂ ((catalan (k-1):ℤ)*2^j*z).natAbs=v₂ (catalan (k-1))+j+v₂ z.natAbs := by
  have c : (catalan (k-1):ℤ)≠0 := by exact_mod_cast cat_nz (k-1)
  rw [int_order_mul (mul_ne_zero c (by positivity)) hz,int_order_mul c (by positivity),
    Int.natAbs_natCast,Int.natAbs_pow]
  change v₂ (catalan (k-1))+v₂ (2^j)+v₂ z.natAbs=_
  rw [v_pow_two]

private theorem lower_summands (k l : ℕ) (hk : 0<k) (hl : 2≤l) :
    (2:ℤ)^(4+ones (k+l-1)) ∣ summand (2*(k+l)+1) k := by
  rw [show 2*(k+l)+1=2*k+(2*l+1) by omega,shifted]
  let z := coeff (2*l+1) (H^(2*k))
  by_cases hz : z=0
  · change _ ∣ _*_ *z
    simp [hz]
  have c : (catalan (k-1):ℤ)≠0 := by exact_mod_cast cat_nz (k-1)
  have nonzero := mul_ne_zero (mul_ne_zero c (by positivity : (2:ℤ)^(2*l+1)≠0)) hz
  change _ ∣ (catalan (k-1):ℤ)*2^(2*l+1)*z
  rw [int_dvd_pow_iff _ nonzero,scaled_order _ _ _ hz]
  have a := cat_val (k-1)
  have b := ones_succ (k-1)
  rw [show k-1+1=k by omega] at a b
  have bound := weighted_odd k l hk.ne' z hz
    (exponent_dvd_weighted_coeff H _ _ (by omega))
  have high := ones_add_le (k-1) l
  rw [show k-1+l=k+l-1 by omega] at high
  have low := Nat.digit_sum_le 2 l
  change ones l ≤ l at low
  omega

private theorem penultimate_even (m : ℕ) :
    let k:=2*m+1
    let order:=3+ones k
    (2:ℤ)^order ∣ summand (2*(k+1)+1) k ∧
      ¬(2:ℤ)^(order+1) ∣ summand (2*(k+1)+1) k := by
  dsimp only
  let k:=2*m+1
  let z:=coeff 3 (H^(2*k))
  have hz : z≠0 := (cubic_odd m).1
  have vz : v₂ z.natAbs=1 := (cubic_odd m).2
  change (2:ℤ)^(3+ones k) ∣ summand (2*(k+1)+1) k ∧ ¬(2:ℤ)^(3+ones k+1) ∣ summand (2*(k+1)+1) k
  rw [show 2*(k+1)+1=2*k+3 by omega,shifted]
  have c : (catalan (k-1):ℤ)≠0 := by exact_mod_cast cat_nz (k-1)
  have nonzero := mul_ne_zero (mul_ne_zero c (by decide : (2:ℤ)^3≠0)) hz
  rw [int_dvd_pow_iff _ nonzero,int_dvd_pow_iff _ nonzero,scaled_order k 3 z hz,vz]
  have a := cat_val (k-1)
  rw [show k-1+1=k by dsimp [k]] at a
  omega


private theorem raw_even (m : ℕ) :
    (2:ℤ)^(4+ones (2*m+1)) ∣ coeff (2*((2*m+1)+1)+1) u := by
  rw [coeff_u _ (by omega)]
  cases m with
  | zero =>
    norm_num [ones,catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose]
  | succ n =>
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    have low:=Nat.digit_sum_le 2 (2*(n+1)+1)
    change ones (2*(n+1)+1) ≤ 2*(n+1)+1 at low
    omega

/-- Exact residual order at positive indices divisible by four. Here h=2m+2,
hence the actual sequence index is 4m+4, and L=4h C_(h−1). -/
theorem source_signed_four (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4) (m : ℕ) :
    let h := 2*m+2
    let L := (catalan (h-1):ℤ)*4*h
    let z := coeff (4*m+4) A+L
    z≠0 ∧ v₂ z.natAbs=v₂ L.natAbs+1 := by
  dsimp only
  let k:=2*m+1
  let h:=k+1
  let N:=2*h+1
  let S:=Finset.Icc 1 h
  let L:ℤ:=(catalan (h-1):ℤ)*4*h
  rw [series_unique A source,←coeff_succ_X_mul,show 4*m+4+1=N by dsimp [N,h,k];omega]
  change coeff N (X*series)+L≠0 ∧ v₂ (coeff N (X*series)+L).natAbs=v₂ L.natAbs+1
  have dec : coeff N (X*series)=coeff N u-∑ j∈S,summand N j := by
    rw [coeff_decomposition,show N/2=h by dsimp [N];omega]; rfl
  have hh : 0<h := by dsimp [h];omega
  have hk : 0<k := by dsimp [k];omega
  have mem : h∈S := Finset.mem_Icc.mpr ⟨hh,le_rfl⟩
  have kmem : k∈S.erase h := Finset.mem_erase.mpr
    ⟨by dsimp [h];omega,Finset.mem_Icc.mpr ⟨hk,by dsimp [h];omega⟩⟩
  have top : summand N h=L := by
    dsimp only [N,L]
    rw [shifted,H_pow_coeff_one]
    push_cast; ring
  let R:=(S.erase h).erase k
  have correction : coeff N (X*series)+L=coeff N u-(summand N k+∑ j∈R,summand N j) := by
    rw [dec,←Finset.add_sum_erase S (summand N) mem,top,
      ←Finset.add_sum_erase (S.erase h) (summand N) kmem]
    dsimp only [R];ring
  have tail (j) (hj:j∈R) : (2:ℤ)^(3+ones k+1) ∣ summand N j := by
    obtain ⟨ne1,mem1⟩:=Finset.mem_erase.mp hj
    obtain ⟨ne2,mem2⟩:=Finset.mem_erase.mp mem1
    have range:=Finset.mem_Icc.mp mem2
    let l:=h-j
    have hl : 2≤l := by dsimp [l,h] at *;omega
    have eq : j+l=h := by dsimp [l];omega
    have bound:=lower_summands j l range.1 hl
    rw [eq,show h-1=k by dsimp [h]] at bound
    simpa only [show 3+ones k+1=4+ones k by omega] using bound
  have lead:=penultimate_even m
  have raw : (2:ℤ)^(3+ones k+1) ∣ coeff N u := by
    rw [show 3+ones k+1=4+ones k by omega]
    exact raw_even m
  obtain ⟨dv,nd⟩:=exact_two_adic_dominance (3+ones k) (coeff N u)
    (summand N k) R (summand N) raw lead.1 lead.2 tail
  have leadOrd:=odd_leading h hh
  have Lval : v₂ L.natAbs=2+ones k := by
    have a:=exact_dvd_valuation _ _ leadOrd.1 leadOrd.2
    change v₂ L.natAbs=2+ones (h-1) at a
    simpa only [show h-1=k by dsimp [h]] using a
  rw [correction,Lval]
  refine ⟨fun eq => nd (eq ▸ dvd_zero _),?_⟩
  trans 3+ones k
  · exact exact_dvd_valuation _ _ dv nd
  omega

#print axioms third_catalan_power
#print axioms source_signed_four
end GovernedDiscovery.A186997.Signed
