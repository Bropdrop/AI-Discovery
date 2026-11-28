import WeightedSubstitution
import PointedPolynomialExistence

/-! All slopes in the binomial family, including zero divisors. -/

namespace GovernedDiscovery.NonunitBinomial
open PowerSeries GeneralizedParity WeightedRepunit PolynomialRigidity

/-- Cancelling the fixed natural factor c changes the divisibility modulus to m/gcd(m,c). -/
theorem cancel_slope (m c z : ℕ) (hm : 0 < m) :
    m ∣ c*z ↔ m/m.gcd c ∣ z := by
  let g := m.gcd c
  let q := m/g
  let r := c/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left c hm
  have cg : g*r=c := by simpa only [g,r,Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_right m c)
  have mg : g*q=m := by simpa only [g,q,Nat.mul_comm] using Nat.div_mul_cancel (Nat.gcd_dvd_left m c)
  have cp : q.Coprime r := Nat.coprime_div_gcd_div_gcd hg
  calc
    m ∣ c*z ↔ g*q ∣ g*(r*z) := by rw [← Nat.mul_assoc, cg, mg]
    _ ↔ q ∣ r*z := Nat.mul_dvd_mul_iff_left hg
    _ ↔ q ∣ z := ⟨cp.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h r⟩

private noncomputable def liftSeries (m d c a : ℕ) (A : PowerSeries ℕ) :
    PowerSeries (ZMod m) :=
  C (c : ZMod m) * rescale ((a*c^(d-1) : ℕ) : ZMod m) (map (Nat.castRingHom (ZMod m)) A)

private theorem lift_coeff (m d c a n : ℕ) (A : PowerSeries ℕ) :
    coeff n (liftSeries m d c a A) =
      ((c*((a*c^(d-1))^n * coeff n A) : ℕ) : ZMod m) := by
  simp only [liftSeries, coeff_C_mul, coeff_rescale, coeff_map, Nat.coe_castRingHom,
    Nat.cast_mul, Nat.cast_pow]

/-- Scaling by a possibly noninvertible slope still gives a model for *binomial* drivers. -/
private theorem model_fixed (m d c a : ℕ) (hd : 0<d) (A : PowerSeries ℕ)
    (hA : A=1+X*A^d) :
    let S := X*expand d hd.ne' (liftSeries m d c a A)
    S = X*(C (c : ZMod m)+C (a : ZMod m)*S^d) := by
  let c' : PowerSeries (ZMod m) := C (c : ZMod m)
  let a' : PowerSeries (ZMod m) := C (a : ZMod m)
  let w := a*c^(d-1)
  let w' : PowerSeries (ZMod m) := C (w : ZMod m)
  let B := rescale (w : ZMod m) (map (Nat.castRingHom (ZMod m)) A)
  let E := expand d hd.ne' B
  have eq : map (Nat.castRingHom (ZMod m)) A =
       1+X*(map (Nat.castRingHom (ZMod m)) A)^d := by
    simpa using congrArg (map (Nat.castRingHom (ZMod m))) hA
  have weighted : B=1+w'*X*B^d := by
    simpa only [B,w',map_add,map_one,map_mul,map_pow,rescale_X] using
      congrArg (rescale (w : ZMod m)) eq
  have ex : E=1+w'*X^d*E^d := by
    calc
      E = expand d hd.ne' (1+w'*X*B^d) := congrArg (expand d hd.ne') weighted
      _ = _ := by simp only [map_add,map_one,map_mul,map_pow,expand_X,w',expand_C,E]
  have scale : c'*w' = a'*c'^d := by
    dsimp only [c',w',a',w]
    rw [← map_mul, ← map_pow, ← map_mul, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
    apply congrArg C
    apply congrArg (fun n : ℕ => (n : ZMod m))
    calc
      c*(a*c^(d-1)) = a * (c^(d-1)*c) := by ac_rfl
      _ = a*c^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have inside : expand d hd.ne' (liftSeries m d c a A) = c'*E := by
    change expand d hd.ne' (C (c : ZMod m)*B) = _
    rw [map_mul, expand_C]
  dsimp only
  rw [inside]
  change X*(c'*E) = X*(c'+a'*(X*(c'*E))^d)
  apply congrArg (X*·)
  calc
    c'*E = c'*(1+w'*X^d*E^d) := congrArg (c'*·) ex
    _ = c'+(c'*w')*X^d*E^d := by ring
    _ = _ := by rw [scale, mul_pow, mul_pow]; ring

private theorem binomial_unique {m d c a : ℕ} {S T : PowerSeries (ZMod m)}
    (hS : S=X*(C (c : ZMod m)+C (a : ZMod m)*S^d))
    (hT : T=X*(C (c : ZMod m)+C (a : ZMod m)*T^d)) : S=T := by
  let P := Polynomial.C (c : ZMod m)+Polynomial.C (a : ZMod m)*Polynomial.X^d
  have make (U : PowerSeries (ZMod m)) (h : U=X*(C (c : ZMod m)+C (a : ZMod m)*U^d)) :
      U=solution P := solution_unique P (by simpa [P,Polynomial.eval₂_add,Polynomial.eval₂_mul] using h)
  exact (make S hS).trans (make T hT).symm

private theorem index_cancel {d k : ℕ} (hd : 0<d) :
    (∃ j, d*k+1=repunitIndex d (j+1)) ↔ ∃ j, k=repunitIndex d j := by
  constructor
  · rintro ⟨j,h⟩; exact ⟨j,Nat.eq_of_mul_eq_mul_left hd (Nat.succ.inj h)⟩
  · rintro ⟨j,rfl⟩; exact ⟨j,rfl⟩

private theorem expand_support {R : Type*} [CommRing R] (d : ℕ) (hd : 0<d) (B : PowerSeries R) :
    (∀ n, coeff n (X*expand d hd.ne' B) ≠ 0 ↔ ∃ k, n=repunitIndex d (k+1)) ↔
    (∀ n, coeff n B ≠ 0 ↔ ∃ k, n=repunitIndex d k) := by
  constructor
  · intro all n
    simpa only [coeff_succ_X_mul,coeff_expand_mul,index_cancel hd] using all (d*n+1)
  · intro all n
    cases n with
    | zero => simp [repunitIndex,coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [coeff_succ_X_mul]
      by_cases dv : d∣n
      · obtain ⟨j,rfl⟩ := dv
        rw [coeff_expand_mul,index_cancel hd,all]
      · rw [coeff_expand_of_not_dvd _ _ _ dv]
        refine ⟨fun h => (h rfl).elim,?_⟩
        rintro ⟨k,h⟩
        exact (dv ⟨_,Nat.succ.inj h⟩).elim

/-- If the reduced modulus is one, the unique solution is identically zero. -/
theorem quotient_one_zero {m d c a : ℕ} (hm : 0<m) (hq : m/m.gcd c=1)
    (S : PowerSeries (ZMod m)) (hS : S=X*(C (c : ZMod m)+C (a : ZMod m)*S^d)) (hd : 0<d) :
    S=0 := by
  have dv : m ∣ c := by
    simpa using (cancel_slope m c 1 hm).mpr (by rw [hq])
  have zero := (ZMod.natCast_eq_zero_iff c m).mpr dv
  apply binomial_unique hS
  simp [zero,zero_pow hd.ne']

/-- Complete iff with no restriction on the slope c or top coefficient a. -/
theorem arbitrary_slope_support_iff (m d c a : ℕ) (hm : 1<m) (hd : 1<d)
    (S : PowerSeries (ZMod m)) (hS : S=X*(C (c : ZMod m)+C (a : ZMod m)*S^d)) :
    (∀ n, coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex d (k+1)) ↔
    let q := m/m.gcd c
    let w := a*c^(d-1)
    1<q ∧ ∃ p u r : ℕ, p.Prime ∧ q=p*u ∧ ¬p∣w ∧ u∣w^2 ∧ d=p^r := by
  have positive : 0<m := by omega
  have dpos : 0<d := by omega
  let q := m/m.gcd c
  have qpos : 0<q := Nat.div_gcd_pos_of_pos_left c positive
  change _ ↔ 1<q ∧ _
  by_cases large : 1<q
  · obtain ⟨A, h, _⟩ := existsUnique_with_offset (R := ℕ) d 0
    have hA : A=1+X*A^d := by simpa using h
    have model := binomial_unique hS (model_fixed m d c a dpos A hA)
    rw [model, expand_support d dpos]
    simp only [lift_coeff, ne_eq, ZMod.natCast_eq_zero_iff, cancel_slope m c _ positive]
    exact ((weighted_support_iff q d (a*c^(d-1)) large hd A hA)).trans
      ⟨fun h => ⟨large,h⟩, And.right⟩
  · have qone : q=1 := by omega
    rw [quotient_one_zero positive qone S hS dpos]
    constructor
    · intro h
      have nonzero := (h 1).mpr ⟨0,by simp [repunitIndex]⟩
      exact (nonzero (map_zero _)).elim
    · exact fun h => (large h.1).elim

/-- Each member of the family exists uniquely before any support test is applied. -/
theorem existsUnique_binomial (m d c a : ℕ) :
    ∃! S : PowerSeries (ZMod m), S=X*(C (c : ZMod m)+C (a : ZMod m)*S^d) := by
  let P := Polynomial.C (c : ZMod m)+Polynomial.C (a : ZMod m)*Polynomial.X^d
  simpa only [P,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow] using existsUnique_pointed P

/-- A genuinely nonunit slope and composite reduced modulus occur together.
At m=24 the slope 2 gives q=12 and the weight 4. -/
theorem slope_two_mod_twenty_four (S : PowerSeries (ZMod 24)) (hS : S=X*(C 2+S^3)) :
    ∀ n, coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex 3 (k+1) := by
  apply (arbitrary_slope_support_iff 24 3 2 1 (by decide) (by decide) S (by simpa using hS)).mpr
  exact ⟨by decide,3,4,1,by decide,by decide,by decide,by decide,by decide⟩

#print axioms existsUnique_binomial
#print axioms slope_two_mod_twenty_four
#print axioms cancel_slope
#print axioms quotient_one_zero
#print axioms arbitrary_slope_support_iff

end GovernedDiscovery.NonunitBinomial
