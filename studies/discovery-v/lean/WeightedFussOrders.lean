import WeightedFussBallot
import WeightedFussArithmetic
import FussValuations

/-! Exact prime-adic coefficient valuations for the weighted Fuss–Catalan
source over the integers and natural numbers, at every arity d≥2. -/
namespace GovernedDiscovery.WeightedFuss
open PowerSeries

/-- The defining equation has exactly one integer solution, also at weight zero. -/
theorem unique_weighted (d : ℕ) (hd : 2≤d) (t : ℤ) :
    ∃! B : PowerSeries ℤ, B=1+C t*X*B^d := by
  obtain ⟨A,ha⟩:=weighted_exists d t
  refine ⟨A,ha,fun B hb => ?_⟩
  apply PowerSeries.ext
  intro n
  have eq:(((d-1)*n+1:ℕ):ℤ)*coeff n B=(((d-1)*n+1:ℕ):ℤ)*coeff n A :=
    (weight_closed d hd t B hb n).trans (weight_closed d hd t A ha n).symm
  exact mul_left_cancel₀ (by exact_mod_cast (by omega : (d-1)*n+1≠0)) eq

/-- This is the additive identity of valuations, keeping the denominator visible. -/
theorem source_order (d : ℕ) (hd : 2≤d) (t : ℤ) (ht : t≠0)
    (B : PowerSeries ℤ) (source : B=1+C t*X*B^d) (p n : ℕ) :
    coeff n B≠0 ∧
    (coeff n B).natAbs.factorization p+((d-1)*n+1).factorization p=
      n*t.natAbs.factorization p+((d*n).choose n).factorization p :=
  order_from_product d n p hd t _ ht (weight_closed d hd t B source n)

/-- Explicit coefficient as the weight power times the ordinary Fuss–Catalan
number used by the earlier prime-power arity theorem. Also valid at t=0. -/
theorem source_eq_fuss_number (d : ℕ) (hd : 2≤d) (t : ℤ) (B : PowerSeries ℤ)
    (source : B=1+C t*X*B^d) (n : ℕ) : coeff n B=t^n*(Fuss.number d n:ℤ) := by
  have split : (d-1)*n+n=d*n := by
    calc _ = (d-1+1)*n := by ring
         _ = _ := by rw [show d-1+1=d by omega]
  have q:=Nat.div_mul_cancel (Fuss.denominator_dvd d n)
  change Fuss.number d n*(d*n+1)=(d*n+1).choose n at q
  have c:=Nat.choose_mul_succ_eq (d*n) n
  rw [show d*n+1-n=(d-1)*n+1 by omega,←q] at c
  have id : (d*n).choose n=Fuss.number d n*((d-1)*n+1) := by
    apply mul_right_cancel₀ (b:=d*n+1) (by omega)
    nlinarith only [c]
  have rel:=weight_closed d hd t B source n
  rw [id] at rel
  push_cast at rel
  apply mul_left_cancel₀ (a:=(((d-1)*n+1:ℕ):ℤ)) (by exact_mod_cast (by omega : (d-1)*n+1≠0))
  push_cast
  linear_combination rel

/-- The usual valuation formula with subtraction is valid at each prime. -/
theorem source_prime_order (d : ℕ) (hd : 2≤d) (t : ℤ) (ht : t≠0)
    (B : PowerSeries ℤ) (source : B=1+C t*X*B^d) {p : ℕ} (_hp : p.Prime) (n : ℕ) :
    (coeff n B).natAbs.factorization p=
      n*t.natAbs.factorization p+((d*n).choose n).factorization p-
        ((d-1)*n+1).factorization p := by
  have e:=(source_order d hd t ht B source p n).2
  omega

/-- The digit expression applies without any coprimality assumption on
the denominator, and includes index zero. -/
theorem source_digit_order (d : ℕ) (hd : 2≤d) (t : ℤ) (ht : t≠0)
    (B : PowerSeries ℤ) (source : B=1+C t*X*B^d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p-1)*(coeff n B).natAbs.factorization p+MarkedDigitCarry.digitSum p (d*n)+1=
      (p-1)*(n*t.natAbs.factorization p)+MarkedDigitCarry.digitSum p n+
        MarkedDigitCarry.digitSum p ((d-1)*n+1) :=
  digits_from_order _ _ _ _ _ hd hp (source_order d hd t ht B source p n).2

/-- Exact prime-power divisibility test for the source coefficients. -/
theorem source_prime_power_iff (d : ℕ) (hd : 2≤d) (t : ℤ) (ht : t≠0)
    (B : PowerSeries ℤ) (source : B=1+C t*X*B^d) {p : ℕ} (hp : p.Prime) (n e : ℕ) :
    ((p:ℤ)^e ∣ coeff n B) ↔
      (p-1)*e+MarkedDigitCarry.digitSum p (d*n)+1 ≤
        (p-1)*(n*t.natAbs.factorization p)+MarkedDigitCarry.digitSum p n+
          MarkedDigitCarry.digitSum p ((d-1)*n+1) := by
  have nz:=(source_order d hd t ht B source p n).1
  have eq:=source_digit_order d hd t ht B source hp n
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr nz),←eq]
  simp only [Nat.add_le_add_iff_right]
  exact ⟨Nat.mul_le_mul_left _,fun h => Nat.le_of_mul_le_mul_left h (by have:=hp.one_lt;omega)⟩

private theorem map_source (d : ℕ) (t : ℕ) (B : PowerSeries ℕ)
    (source : B=1+C t*X*B^d) :
    let f:=Nat.castRingHom ℤ
    map f B=1+C (t:ℤ)*X*(map f B)^d := by
  dsimp only
  have eq:=congrArg (map (Nat.castRingHom ℤ)) source
  simpa only [map_add,map_mul,map_one,map_pow,map_C,map_X,Nat.coe_castRingHom] using eq

/-- The same weighted source over ℕ has the very same coefficient orders. -/
theorem natural_source_order (d : ℕ) (hd : 2≤d) (t : ℕ) (ht : t≠0)
    (B : PowerSeries ℕ) (source : B=1+C t*X*B^d) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coeff n B≠0 ∧ (coeff n B).factorization p=
      n*t.factorization p+((d*n).choose n).factorization p-((d-1)*n+1).factorization p := by
  let Z:=map (Nat.castRingHom ℤ) B
  have eq:=map_source _ _ _ source
  have nz:=(source_order d hd (t:ℤ) (by exact_mod_cast ht) Z eq p n).1
  have order:=source_prime_order d hd (t:ℤ) (by exact_mod_cast ht) Z eq hp n
  simp only [Z,coeff_map,Nat.coe_castRingHom,Int.natAbs_natCast] at nz order
  exact ⟨by exact_mod_cast nz,order⟩

/-- Existence and uniqueness over ℕ, without assuming a solution has been supplied. -/
theorem natural_unique (d : ℕ) (hd : 2≤d) (t : ℕ) :
    ∃! B : PowerSeries ℕ, B=1+C t*X*B^d := by
  obtain ⟨A,ha⟩:=weighted_exists d t
  refine ⟨A,ha,fun B hb => ?_⟩
  have eq:map (Nat.castRingHom ℤ) B=map (Nat.castRingHom ℤ) A :=
    (unique_weighted d hd (t:ℤ)).unique (map_source d t B hb) (map_source d t A ha)
  apply PowerSeries.ext
  intro n
  have c:=congrArg (coeff n) eq
  simpa only [coeff_map,Nat.coe_castRingHom,Int.natCast_inj] using c

/-- The excluded zero-weight case has an explicit solution. -/
theorem zero_weight (d : ℕ) (B : PowerSeries ℤ) (source : B=1+C (0:ℤ)*X*B^d) : B=1 := by
  simpa using source

/-- Nonvacuity, nonvanishing, and exact prime orders simultaneously in the
original integer source equation. -/
theorem weighted_prime_resolution (d : ℕ) (hd : 2≤d) (t : ℤ) (ht : t≠0) :
    ∃! B : PowerSeries ℤ, (B=1+C t*X*B^d) ∧ ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      coeff n B≠0 ∧ (coeff n B).natAbs.factorization p=
        n*t.natAbs.factorization p+((d*n).choose n).factorization p-((d-1)*n+1).factorization p := by
  obtain ⟨A,ha,unique⟩:=unique_weighted d hd t
  exact ⟨A,⟨ha,fun p hp n => ⟨(source_order d hd t ht A ha p n).1,
    source_prime_order d hd t ht A ha hp n⟩⟩,fun B h => unique B h.1⟩

#print axioms source_eq_fuss_number
#print axioms unique_weighted
#print axioms weighted_prime_resolution
#print axioms source_digit_order
#print axioms source_prime_power_iff
#print axioms natural_source_order
#print axioms natural_unique
#print axioms zero_weight
end GovernedDiscovery.WeightedFuss
