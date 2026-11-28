import NonunitBinomialSupport

/-! All degree-bounded polynomial drivers over every residue ring, including nonunit slopes. -/

namespace GovernedDiscovery.NonunitPolynomial
open PowerSeries GeneralizedParity PolynomialRigidity WeightedRepunit

variable {R : Type*} [CommRing R]

/-- Divide P(Y)−P(0) by Y before substituting cY. No division by c is needed. -/
noncomputable def normalized (c : R) (P : Polynomial R) : Polynomial R :=
  1 + Polynomial.X * P.divX.comp (Polynomial.C c * Polynomial.X)

@[simp] theorem normalized_zero (c : R) (P : Polynomial R) : (normalized c P).coeff 0 = 1 := by
  simp [normalized]

theorem normalized_succ (c : R) (P : Polynomial R) (j : ℕ) :
    (normalized c P).coeff (j+1) = P.coeff (j+1)*c^j := by
  simp [normalized,Polynomial.coeff_X_mul,Polynomial.coeff_one,Polynomial.coeff_divX]

theorem normalized_degree (c : R) (P : Polynomial R) (d : ℕ) (hd : P.natDegree ≤ d) :
    (normalized c P).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  cases n with
  | zero => omega
  | succ j => rw [normalized_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn),zero_mul]

/-- Any solution factors by its slope. This is an equality of series without cancellation. -/
theorem factor_solution (c : R) (P : Polynomial R) (h0 : P.coeff 0 = c)
    (S : PowerSeries R) (hS : S=X*P.eval₂ C S) : S=C c*solution (normalized c P) := by
  let T := solution (normalized c P)
  have hT : T = X*(normalized c P).eval₂ C T := solution_equation _
  have shift : P.eval₂ C (C c*T) = (C c*T)*P.divX.eval₂ C (C c*T)+C c := by
    calc
      _ = (Polynomial.X*P.divX+Polynomial.C (P.coeff 0)).eval₂ C (C c*T) :=
        congrArg (fun L : Polynomial R => L.eval₂ C (C c*T)) (Polynomial.X_mul_divX_add P).symm
      _ = _ := by simp [Polynomial.eval₂_add,Polynomial.eval₂_mul,h0]
  have hd : (normalized c P).eval₂ C T = 1 + T*P.divX.eval₂ C (C c*T) := by
    simp [normalized,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_comp]
  have model : C c*T = X*P.eval₂ C (C c*T) := by
    rw [shift]
    rw [hd] at hT
    calc
      C c*T = C c*(X*(1+T*P.divX.eval₂ C (C c*T))) := congrArg (C c*·) hT
      _ = _ := by ring
  exact (solution_unique P hS).trans (solution_unique P model).symm

private theorem map_pointed {D : Type*} [CommRing D] (f : R →+* D) (Q : Polynomial R)
    (T : PowerSeries R) (h : T=X*Q.eval₂ C T) :
    map f T = X*(Q.map f).eval₂ C (map f T) := by
  have e := congrArg (map f) h
  rw [map_mul,map_X,Polynomial.hom_eval₂] at e
  rw [Polynomial.eval₂_map]
  have hc : (map f).comp C = C.comp f := RingHom.ext fun t => map_C f t
  rwa [hc] at e

private theorem shape_iff (Q : Polynomial R) (d : ℕ) (hd : 0<d) (hQ : Q.natDegree ≤ d)
    (q0 : Q.coeff 0=1) :
    Q=1+Polynomial.C (Q.coeff d)*Polynomial.X^d ↔ ∀ j, 0<j → j<d → Q.coeff j=0 := by
  constructor
  · intro eq j hj hjd
    have e := congrArg (fun V : Polynomial R => V.coeff j) eq
    simpa [Polynomial.coeff_one,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hj.ne',hjd.ne] using e
  · intro low
    ext j
    rw [Polynomial.coeff_add,Polynomial.coeff_one,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    by_cases z : j=0
    · subst j; simp [q0,hd.ne]
    by_cases top : j=d
    · subst j; simp [hd.ne']
    by_cases lt : j<d
    · simp [low j (by omega) lt, z, top]
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega : d<j)),z,top]

/-- No unit or regularity assumptions. The intermediate coefficients are tested only
after multiplication by the appropriate power of the actual slope c. -/
theorem all_bounded_drivers_iff (m d c : ℕ) (hm : 1<m) (hd : 1<d)
    (P : Polynomial (ZMod m)) (h0 : P.coeff 0=(c : ZMod m)) (hdeg : P.natDegree ≤ d)
    (S : PowerSeries (ZMod m)) (hS : S=X*P.eval₂ C S) :
    (∀ n, coeff n S ≠ 0 ↔ ∃ k, n=repunitIndex d (k+1)) ↔
    let q := m/m.gcd c
    let w := (P.coeff d).val * c^(d-1)
    1<q ∧ (∀ j, 0<j → j<d → P.coeff j*(c : ZMod m)^j=0) ∧
      ∃ p u r : ℕ, p.Prime ∧ q=p*u ∧ ¬p∣w ∧ u∣w^2 ∧ d=p^r := by
  let q := m/m.gcd c
  let w := (P.coeff d).val*c^(d-1)
  let Q := normalized (c : ZMod m) P
  let T := solution Q
  have hp : 0<m := by omega
  let : NeZero m := ⟨hp.ne'⟩
  have qpos : 0<q := Nat.div_gcd_pos_of_pos_left c hp
  let f := ZMod.castHom (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m c) : q ∣ m) (ZMod q)
  have reduced_zero (v : ZMod m) : f v=0 ↔ (c : ZMod m)*v=0 := by
    obtain ⟨z,rfl⟩ := ZMod.natCast_zmod_surjective v
    rw [map_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff,
      NonunitBinomial.cancel_slope m c z hp]
  have factored : S=C (c : ZMod m)*T := factor_solution (c : ZMod m) P h0 S hS
  change _ ↔ 1<q ∧ _ ∧ _
  by_cases large : 1<q
  · have hred := map_pointed f Q T (solution_equation Q)
    have deg : (Q.map f).natDegree ≤ d := Polynomial.natDegree_map_le.trans (normalized_degree _ P d hdeg)
    have qzero : (Q.map f).coeff 0=1 := by simp [Q,Polynomial.coeff_map]
    have cj (j : ℕ) : (Q.map f).coeff (j+1) = f (P.coeff (j+1)*(c : ZMod m)^j) := by
      rw [Polynomial.coeff_map,normalized_succ]
    have cq (j : ℕ) (hj : 0<j) : (Q.map f).coeff j=0 ↔ P.coeff j*(c : ZMod m)^j=0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [cj,reduced_zero,pow_succ]
      have commute : (c : ZMod m) * (P.coeff (k+1) * (c : ZMod m)^k) = P.coeff (k+1) * ((c : ZMod m)^k*c) := by ac_rfl
      rw [commute]
    have normalized_top : (w : ZMod q)=(Q.map f).coeff d := by
      obtain ⟨j,hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
      have tmp := congrArg f (ZMod.natCast_zmod_val (P.coeff d))
      rw [map_natCast] at tmp
      change (((P.coeff d).val * c^(d-1) : ℕ) : ZMod q) = _
      rw [Nat.cast_mul, Nat.cast_pow, tmp, hd', cj, map_mul, map_pow, map_natCast]
      simp
    have binary := bounded_polynomial_support_iff large hd hred qzero deg normalized_top
    have transfer : (∀ n, coeff n S≠0 ↔ ∃ k,n=repunitIndex d (k+1)) ↔
        ∀ n, coeff n (map f T)≠0 ↔ ∃ k,n=repunitIndex d (k+1) := by
      simp only [factored,coeff_C_mul,coeff_map,ne_eq,reduced_zero]
    rw [transfer,binary,normalized_top,shape_iff _ d (by omega) deg qzero]
    simp only [large,true_and]
    apply and_congr_left
    intro _
    exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => cq j hj
  · have qone : q=1 := by omega
    have dv : m∣c := by simpa using (NonunitBinomial.cancel_slope m c 1 hp).mpr (by change q∣1; rw [qone])
    have zero : S=0 := by rw [factored,(ZMod.natCast_eq_zero_iff c m).mpr dv,map_zero,zero_mul]
    constructor
    · intro hs
      have nz := (hs 1).mpr ⟨0,by simp [repunitIndex]⟩
      exact (nz (by simp [zero])).elim
    · exact fun h => (large h.1).elim

#print axioms factor_solution
#print axioms all_bounded_drivers_iff

end GovernedDiscovery.NonunitPolynomial
