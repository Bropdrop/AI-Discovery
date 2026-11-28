import A186997DyadicResolution

/-! Explicit source-level failures of the first-omitted-term principle at
odd primes and at the binary cutoff L=1. -/
namespace GovernedDiscovery.A186997.TailOrders
open PowerSeries

private theorem last_two (A : PowerSeries ℤ) (src : A=1+X*A^3+X^2*A^4)
    (h r L : ℕ) (hr : r≤1) (eq : h=L+2) :
    residual A h r L=term (2*h+r) 1-term (2*h+r) 2 := by
  let N:=2*h+r
  let S:=Finset.Icc 1 h
  let P:=S.filter (fun k => h-L<k)
  let R:=S.filter (fun k => k≤h-L)
  have split : (∑ k∈P,term N k)+(∑ k∈R,term N k)=∑ k∈S,term N k := by
    simpa only [P,R,not_lt] using Finset.sum_filter_add_sum_filter_not S (fun k => h-L<k) (term N)
  have small : R={1,2} := by
    ext k
    simp only [R,S,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  have dec : coeff N (X*series)=coeff N u-∑ k∈S,term N k := by
    rw [coeff_decomposition,show N/2=h by dsimp [N];omega]
    rfl
  rw [small] at split
  simp only [Finset.sum_pair (by decide : (1:ℕ)≠2)] at split
  change coeff (N-1) A+(∑ k∈P,term N k)=term N 1-term N 2
  rw [series_unique A src,←coeff_succ_X_mul,show N-1+1=N by dsimp [N];omega,dec,
    raw_endpoint N (by dsimp [N];omega)]
  omega

private theorem k2_value (j v : ℕ) (check : (2*j+4)*v=4*(2*j+4).choose j) :
    term (4+j) 2=(2:ℤ)^j*(v : ℤ) := by
  have b:=Signed.catalan_power_ballot 4 j
  have f : ((2*j+4:ℕ):ℤ)*(v:ℤ)=(4:ℤ)*↑((2*j+4).choose j) := by exact_mod_cast check
  have z : coeff j (H^4)=(v:ℤ) := mul_left_cancel₀ (by positivity) (b.trans f.symm)
  change (catalan 1:ℤ)*coeff (4+j) (u^4)=_
  rw [coeff_u_pow,z,catalan_one,Nat.cast_one,one_mul]

private theorem endpoint_numeric (N : ℕ) (hN : 2≤N) :
    2*term N 1=(2:ℤ)^(N-1)*(catalan (N-1):ℤ) :=
  (raw_endpoint N hN).symm.trans (coeff_u N (by omega))

/-- At p=3 the first omitted term is a unit while the true dyadic
residual is divisible by 9 but not 27. -/
theorem three_counterexample (A : PowerSeries ℤ) (src : A=1+X*A^3+X^2*A^4) :
    term 9 2=18304 ∧ residual A 4 1 2=164736 ∧
    term 9 2%3=1 ∧ residual A 4 1 2%27=9 := by
  have a:=endpoint_numeric 9 (by decide)
  have b:=k2_value 5 572 (by decide)
  have e:=last_two A src 4 1 2 (by decide) (by decide)
  norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose] at a
  norm_num at b e
  omega

/-- At p=5 the first omitted term has order 1 and the true residual is a unit. -/
theorem five_counterexample (A : PowerSeries ℤ) (src : A=1+X*A^3+X^2*A^4) :
    term 8 2=2640 ∧ residual A 4 0 2=24816 ∧
    term 8 2%25=15 ∧ residual A 4 0 2%5=1 := by
  have a:=endpoint_numeric 8 (by decide)
  have b:=k2_value 4 165 (by decide)
  have e:=last_two A src 4 0 2 (by decide) (by decide)
  norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose] at a
  norm_num at b e
  omega

/-- At L=1, binary orders 7 and 8 show why the dyadic hierarchy requires e>0. -/
theorem cutoff_one_counterexample (A : PowerSeries ℤ) (src : A=1+X*A^3+X^2*A^4) :
    term 7 2=384 ∧ residual A 3 1 1=3840 ∧
    term 7 2%256=128 ∧ residual A 3 1 1%512=256 := by
  have a:=endpoint_numeric 7 (by decide)
  have b:=k2_value 3 48 (by decide)
  have e:=last_two A src 3 1 1 (by decide) (by decide)
  norm_num [catalan_eq_centralBinom_div,Nat.centralBinom,Nat.choose] at a
  norm_num at b e
  omega

#print axioms three_counterexample
#print axioms five_counterexample
#print axioms cutoff_one_counterexample
end GovernedDiscovery.A186997.TailOrders
