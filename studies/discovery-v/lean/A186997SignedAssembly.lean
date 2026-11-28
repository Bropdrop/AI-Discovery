import A186997SignedTail
import A186997SignedBoundaries

namespace GovernedDiscovery.A186997.Signed
open PowerSeries GovernedDiscovery.Hanna

/-- The exact finite-sum assembly for the two tied Catalan terms. -/
theorem source_pair_assembly (A : PowerSeries ℤ) (source : A=1+X*A^3+X^2*A^4)
    (h : ℕ) (hh : 5≤h) (odd : h%2=1)
    (pairOrder :
      let t := fun k : ℕ => (catalan (k-1):ℤ)*coeff (2*h+1) (u^(2*k))
      let p := t (h-1)+t (h-2)
      p≠0 ∧ v₂ p.natAbs=2+ones (h-1)+3+v₂ (h-1)+v₂ (h+1)) :
    let L := (catalan (h-1):ℤ)*4*h
    let z := coeff (2*h) A+L
    z≠0 ∧ v₂ z.natAbs=v₂ L.natAbs+3+v₂ (h-1)+v₂ (h+1) := by
  let N:=2*h+1
  let S:=Finset.Icc 1 h
  let t (k : ℕ):=(catalan (k-1):ℤ)*coeff N (u^(2*k))
  let L:ℤ:=(catalan (h-1):ℤ)*4*h
  let p:=t (h-1)+t (h-2)
  let v:=2+ones (h-1)+3+v₂ (h-1)+v₂ (h+1)
  change p≠0 ∧ v₂ p.natAbs=v at pairOrder
  change coeff (2*h) A+L≠0 ∧ v₂ (coeff (2*h) A+L).natAbs=_
  rw [series_unique A source,←coeff_succ_X_mul]
  have dec : coeff N (X*series)=coeff N u-∑ k∈S,t k := by
    rw [coeff_decomposition,show N/2=h by dsimp [N];omega]
  have mem : h∈S := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have m1 : h-1∈S.erase h := Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have m2 : h-2∈(S.erase h).erase (h-1) := Finset.mem_erase.mpr ⟨by omega,
    Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩⟩
  have top : t h=L := by
    dsimp only [N,t,L]
    rw [coeff_u_pow,H_pow_coeff_one]
    push_cast; ring
  let R:=((S.erase h).erase (h-1)).erase (h-2)
  have correction : coeff N (X*series)+L=coeff N u-(p+∑ k∈R,t k) := by
    rw [dec,←Finset.add_sum_erase S t mem,top,
      ←Finset.add_sum_erase (S.erase h) t m1,
      ←Finset.add_sum_erase ((S.erase h).erase (h-1)) t m2]
    dsimp only [R,p];ring
  have orderstep : v+1=2+ones (h-1)+4+v₂ (h-1)+v₂ (h+1) := by dsimp [v];omega
  have tail (k) (hk:k∈R) : (2:ℤ)^(v+1) ∣ t k := by
    obtain ⟨ne2,m2⟩:=Finset.mem_erase.mp hk
    obtain ⟨ne1,m1⟩:=Finset.mem_erase.mp m2
    obtain ⟨ne0,m0⟩:=Finset.mem_erase.mp m1
    have inside:=Finset.mem_Icc.mp m0
    rw [orderstep]
    exact source_long_tail h k (h-k) hh odd inside.1 (by omega) (by omega)
  have raw : (2:ℤ)^(v+1)∣coeff N u := orderstep ▸ raw_pair_high h hh odd
  have dvp : (2:ℤ)^v∣p := (int_dvd_pow_iff _ pairOrder.1 _).mpr pairOrder.2.ge
  have ndp : ¬(2:ℤ)^(v+1)∣p := by
    rw [int_dvd_pow_iff _ pairOrder.1,pairOrder.2]; omega
  obtain ⟨dv,nd⟩:=exact_two_adic_dominance v (coeff N u) p R t raw dvp ndp tail
  have base:=odd_leading h (by omega)
  have Lval : v₂ L.natAbs=2+ones (h-1) := exact_dvd_valuation _ _ base.1 base.2
  change coeff N (X*series)+L≠0 ∧ v₂ (coeff N (X*series)+L).natAbs=v₂ L.natAbs+3+v₂ (h-1)+v₂ (h+1)
  rw [correction]
  refine ⟨fun eq => nd (eq ▸ dvd_zero _),?_⟩
  trans v
  · exact exact_dvd_valuation _ _ dv nd
  rw [Lval]

#print axioms source_pair_assembly
end GovernedDiscovery.A186997.Signed
