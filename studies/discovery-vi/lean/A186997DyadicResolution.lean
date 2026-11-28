import A186997DyadicPivot
import A186997Dominance

/-! A source-level hierarchy of exact dyadic truncation errors for A186997. -/
namespace GovernedDiscovery.A186997.TailOrders
open PowerSeries GovernedDiscovery.Hanna

/-- The raw Catalan term is exactly twice the last correction term. -/
theorem raw_endpoint (N : ℕ) (hn : 2≤N) : coeff N u=2*term N 1 := by
  have b := congrArg (coeff N) u_eq
  change coeff N u=coeff N (X+2*u^2) at b
  rw [←map_ofNat (C (R:=ℤ)) 2, map_add, coeff_X, if_neg (by omega), zero_add,
    coeff_C_mul] at b
  simpa [term] using b

/-- Add back the largest-index Catalan terms. The first omitted one has
index k = h-L, or index i = L when counted from the leading end. -/
noncomputable def residual (A : PowerSeries ℤ) (h r L : ℕ) : ℤ :=
  coeff (2*h+r-1) A +
    ∑ k ∈ (Finset.Icc 1 h).filter (fun k => h-L<k), term (2*h+r) k

/-- For every dyadic cutoff 2^e ≥ 2 strictly below h, in each parity,
the residual has exactly the order of its first omitted term. -/
theorem source_dyadic_order (A : PowerSeries ℤ) (src : A=1+X*A^3+X^2*A^4)
    (h r e : ℕ) (hr : r≤1) (he : 0<e) (lh : 2^e<h) :
    residual A h r (2^e)≠0 ∧ v₂ (residual A h r (2^e)).natAbs=orderAt h r (2^e) := by
  let L:=2^e
  let N:=2*h+r
  let K:=h-L
  let S:=Finset.Icc 1 h
  let R:=S.filter (fun k => k≤K)
  let P:=S.filter (fun k => K<k)
  let v:=orderAt h r L
  have posL : 0<L := by dsimp [L];positivity
  have fit : L<h := lh
  have kpos : 1≤K := by dsimp [K];omega
  have kn : K≤h := Nat.sub_le _ _
  have nz (k : ℕ) (k1 : 1≤k) (kh : k≤h) : term N k≠0 := by
    have ne := term_ne_zero k (N-2*k) (by omega)
    rwa [show 2*k+(N-2*k)=N by dsimp [N];omega] at ne
  have value (k : ℕ) (kh : k≤h) : v₂ (term N k).natAbs=orderAt h r (h-k) := by
    simp only [orderAt,show h-(h-k)=k by omega,N]
  have pivot : v₂ (term N K).natAbs=v := rfl
  have dlow : (2:ℤ)^v ∣ term N K := (int_dvd_pow_iff _ (nz K kpos kn) _).mpr (by omega)
  have dhigh : ¬(2:ℤ)^(v+1) ∣ term N K := by
    rw [int_dvd_pow_iff _ (nz K kpos kn)];omega
  have high (k : ℕ) (k1 : 1≤k) (kk : k<K) : v<v₂ (term N k).natAbs := by
    rw [value k (by omega)]
    apply dyadic_strict h r e (h-k) hr he _ (by omega)
    change L<h-k
    dsimp [K] at kk
    omega
  have atOne : v≤v₂ (term N 1).natAbs := by
    by_cases eq : K=1
    · simpa only [eq,pivot,le_refl] using (show v≤v₂ (term N K).natAbs by omega)
    · exact (high 1 le_rfl (by omega)).le
  have raw : (2:ℤ)^(v+1) ∣ coeff N u := by
    rw [raw_endpoint N (by dsimp [N];omega),pow_succ,mul_comm (2:ℤ) (term N 1)]
    exact mul_dvd_mul_right ((int_dvd_pow_iff _ (nz 1 le_rfl (by omega)) _).mpr atOne) _
  have split : (∑ k∈P,term N k)+(∑ k∈R,term N k)=∑ k∈S,term N k := by
    simpa only [P,R,not_lt] using Finset.sum_filter_add_sum_filter_not S (fun k => K<k) (term N)
  have dec : coeff N (X*series)=coeff N u-∑ k∈S,term N k := by
    rw [coeff_decomposition,show N/2=h by dsimp [N];omega]
    rfl
  have rez : residual A h r L=coeff N u-∑ k∈R,term N k := by
    change coeff (N-1) A+(∑ k∈P,term N k)=_
    rw [series_unique A src,←coeff_succ_X_mul,show N-1+1=N by dsimp [N];omega,dec]
    omega
  have mem : K∈R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨kpos,kn⟩,le_rfl⟩
  have tail (k : ℕ) (m : k∈R.erase K) : (2:ℤ)^(v+1)∣term N k := by
    obtain ⟨ne,inside⟩:=Finset.mem_erase.mp m
    obtain ⟨inside,kk⟩:=Finset.mem_filter.mp inside
    obtain ⟨k1,kh⟩:=Finset.mem_Icc.mp inside
    exact (int_dvd_pow_iff _ (nz k k1 kh) _).mpr (high k k1 (by omega))
  have pair := exact_two_adic_dominance v (coeff N u) (term N K) (R.erase K) (term N)
      raw dlow dhigh tail
  change residual A h r L≠0 ∧ v₂ (residual A h r L).natAbs=v
  rw [rez,←Finset.add_sum_erase R (term N) mem]
  exact ⟨fun z => pair.2 (z ▸ dvd_zero _),exact_dvd_valuation _ _ pair.1 pair.2⟩

/-- Explicit digit-sum answer for every actual source residual in the hierarchy. -/
theorem source_dyadic_digits (A : PowerSeries ℤ) (src : A=1+X*A^3+X^2*A^4)
    (h r e : ℕ) (hr : r≤1) (he : 0<e) (lh : 2^e<h) :
    let L:=2^e
    residual A h r L≠0 ∧ v₂ (residual A h r L).natAbs+ones (h+L+r-1)+1 =
      ones (h-L-1)+(2*L+r)+ones (2*L+r)+ones (2*h+r) := by
  obtain ⟨nz,order⟩:=source_dyadic_order A src h r e hr he lh
  exact ⟨nz,by rw [order];exact order_digits h r (2^e) lh⟩

/-- A canonical solution exists in the coefficient ring used by the theorem. -/
theorem source_exists_unique : ∃! A : PowerSeries ℤ, A=1+X*A^3+X^2*A^4 :=
  ⟨series,series_eq,fun A src => series_unique A src⟩

#print axioms raw_endpoint
#print axioms source_dyadic_order
#print axioms source_dyadic_digits
#print axioms source_exists_unique
end GovernedDiscovery.A186997.TailOrders
