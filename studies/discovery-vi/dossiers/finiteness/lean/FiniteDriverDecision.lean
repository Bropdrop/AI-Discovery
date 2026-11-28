import FiniteDriverAllSlopes

/-! Executable finite-support decisions from lists of coefficient representatives. -/
namespace GovernedDiscovery.FiniteDriver
open PowerSeries

/-- Higher[j] represents the coefficient of Y^(j+1). Repeated prime
factors have no effect on the conjunction. This definition is executable. -/
def finiteSupportB (m c : ℕ) (higher : List ℕ) : Bool :=
  (m/m.gcd c).primeFactorsList.all fun p =>
    (List.range higher.length).all fun j => decide (p ∣ (higher[j]?.getD 0)*c^j)

/-- Reflection from executable natural-number input to the actual source.
Lists may contain trailing zeros or noncanonical representatives. -/
theorem finiteSupportB_iff (m c : ℕ) (hm : 0<m) (higher : List ℕ)
    (P : Polynomial (ZMod m)) (hc : P.coeff 0=(c : ZMod m)) (hd : P.natDegree≤higher.length)
    (coef : ∀ j<higher.length, P.coeff (j+1)=(higher[j]?.getD 0 : ℕ))
    (S : PowerSeries (ZMod m)) (src : S=X*P.eval₂ C S) :
    finiteSupportB m c higher=true ↔ IsPolynomialSeries S := by
  let q:=m/m.gcd c
  have qm : q∣m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m c)
  have eq (p : ℕ) (hp : p∈q.primeFactors) (j : ℕ) (hj : j<higher.length) :
      p∣(P.coeff (j+1)).val*c^j ↔ p∣(higher[j]?.getD 0)*c^j := by
    have pd:=dvd_trans (Nat.dvd_of_mem_primeFactors hp) qm
    let f:=ZMod.castHom pd (ZMod p)
    let : NeZero m:=⟨hm.ne'⟩
    have e:=congrArg f (ZMod.natCast_zmod_val (P.coeff (j+1)))
    rw [coef j hj] at e
    rw [map_natCast,map_natCast] at e
    rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_mul,
      coef j hj,e]
  rw [finite_iff_all_slopes m c hm P hc S src]
  simp only [finiteSupportB,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    ←Nat.mem_primeFactors_iff_mem_primeFactorsList] 
  constructor
  · intro h p hp j
    by_cases small : j<higher.length
    · exact (eq p hp j small).mpr (h p hp j small)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree<j+1),ZMod.val_zero,zero_mul]
      exact dvd_zero _
  · exact fun h p hp j hj => (eq p hp j hj).mp (h p hp j)

/-- Boundary checks evaluated by kernel reduction, including a trailing
zero and a noncanonical coefficient representative. -/
theorem decision_examples :
    finiteSupportB 8 2 [2,1]=true ∧ finiteSupportB 8 2 [1,0]=false ∧
    finiteSupportB 12 6 [14,3,0]=true ∧ finiteSupportB 6 1 [2]=false ∧
    finiteSupportB 12 0 [1]=true := by
  have four : Nat.primeFactorsList 4=[2,2] := by
    rw [Nat.primeFactorsList]
    change 2::Nat.primeFactorsList 2=[2,2]
    rw [Nat.primeFactorsList_two]
  have six : Nat.primeFactorsList 6=[2,3] := by
    rw [Nat.primeFactorsList]
    change 2::Nat.primeFactorsList 3=[2,3]
    rw [Nat.primeFactorsList_prime Nat.prime_three]
  simp only [finiteSupportB,show 8/ Nat.gcd 8 2=4 by decide,
    show 12/ Nat.gcd 12 6=2 by decide,show 6/ Nat.gcd 6 1=6 by decide,
    show 12/ Nat.gcd 12 0=1 by decide,four,six,Nat.primeFactorsList_one,Nat.primeFactorsList_two]
  decide

#print axioms decision_examples
#print axioms finiteSupportB_iff
end GovernedDiscovery.FiniteDriver
