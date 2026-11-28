import PriorA402459Reduction
import PriorA402459TwoOnes
import PriorA402459SingleRunAux

namespace A402459.Sparse

private theorem pow3_mod_eight (n : Nat) : 3^n % 8 = 1 ∨ 3^n % 8 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with e | e <;> rw [e] <;> decide

private theorem repunit_mod_four_odd (k : Nat) : repunit (2*k+1) % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, repunit_succ, repunit_succ]
    omega

private theorem coprime_two_apart {p q : Nat} (odd : q%2=1)
    (h : p+2 = 2*q ∨ 2*q+2 = p) : p.Coprime q := by
  let g := p.gcd q
  have gp : g ∣ p := Nat.gcd_dvd_left _ _
  have gq : g ∣ q := Nat.gcd_dvd_right _ _
  have g2q : g ∣ 2*q := Nat.dvd_mul_left_of_dvd gq 2
  have g2 : g ∣ 2 := by
    rcases h with h|h
    · exact (Nat.dvd_add_iff_right gp).mpr (h ▸ g2q)
    · exact (Nat.dvd_add_iff_right g2q).mpr (h ▸ gp)
  have small := Nat.le_of_dvd (by decide : 0 < 2) g2
  have pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  change g = 1
  by_cases he : g=2
  · have : 2 ∣ q := he ▸ gq
    omega
  · omega

private theorem strip_zeros {a : Nat} (unit : a%3=1) :
    ∀ d x : Nat, x^2 = 3^d*a → ∃ r u, d=2*r ∧ u^2=a
  | 0, x, e => ⟨0, x, rfl, by simpa using e⟩
  | 1, x, e => by
    have tab : ∀ z : Fin 9, z.val^2 % 9 ≠ 3 := by decide
    have bad := tab ⟨x%9,Nat.mod_lt _ (by decide)⟩
    have hx := congrArg (fun v : Nat => v%9) e
    simp only [Nat.pow_one] at hx
    rw [Nat.pow_mod, show (3*a)%9 = 3*(a%3) from Nat.mul_mod_mul_left 3 a 3, unit] at hx
    exact False.elim (bad hx)
  | d+2, x, e => by
    have eq : x^2 = 3^2 * (3^d*a) := by rw [e,Nat.pow_add]; grind
    have dv : 3^2 ∣ x^2 := ⟨3^d*a, eq⟩
    obtain ⟨z,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
    rw [Nat.mul_pow] at eq
    have small := Nat.mul_left_cancel (by decide : 0 < 3^2) eq
    obtain ⟨r,u,er,eu⟩ := strip_zeros unit d z small
    exact ⟨r+1,u,by omega,eu⟩

private theorem power_div_three {a : Nat} (ha : 0<a) : 3^a % 3 = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  rw [Nat.pow_succ, Nat.mul_mod_left]

/-- Three digits equal to 1 are impossible for the lower square alone. Factoring out
the common power 3^d leaves 1 + 3^a + 3^b, with a and b positive. -/
theorem three_ones_excluded (d a b x : Nat) (ha : 0<a) (hb : 0<b) :
    x^2 ≠ 3^d * (1 + 3^a + 3^b) := by
  intro eq
  have unit : (1+3^a+3^b)%3=1 := by
    rw [Nat.add_mod, Nat.add_mod 1, power_div_three ha, power_div_three hb]
  obtain ⟨_,u,_,sq⟩ := strip_zeros unit d x eq
  have tab : ∀ z : Fin 8, z.val^2 % 8 = 0 ∨ z.val^2 % 8 = 1 ∨ z.val^2 % 8 = 4 := by decide
  have residues := tab ⟨u%8,Nat.mod_lt _ (by decide)⟩
  have ea := pow3_mod_eight a
  have eb := pow3_mod_eight b
  have h := congrArg (fun n : Nat => n%8) sq
  change (u%8)^2%8=0 ∨ (u%8)^2%8=1 ∨ (u%8)^2%8=4 at residues
  rw [Nat.pow_mod, Nat.add_mod, Nat.add_mod 1] at h
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] at h <;> omega

private theorem twice_repunit (k : Nat) : 2*repunit k+1 = 3^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [repunit_succ,Nat.pow_succ]; omega

private theorem even_square_repunit {h u : Nat} (pos : 0<h)
    (sq : u^2 = repunit (2*h)) : h=1 := by
  let T := 3^h
  have hT : T%3=0 := power_div_three pos
  have Tpos : 0 < T := Nat.pow_pos (by decide)
  have rem := pow3_mod_eight h
  change T%8=1 ∨ T%8=3 at rem
  have e : 2*u^2+1=T*T := by
    rw [sq, twice_repunit, show 2*h=h+h by omega, Nat.pow_add]
  by_cases h1 : T%4=1
  · let p := T-1
    let q := (T+1)/2
    have pEq : p+1=T := by dsimp [p]; omega
    have qEq : 2*q=T+1 := by dsimp [q]; omega
    have qOdd : q%2=1 := by dsimp [q]; omega
    have cop : p.Coprime q := coprime_two_apart qOdd (Or.inl (by omega))
    have factor : u^2 = p*q := by grind
    obtain ⟨z,hz⟩ := Local.coprime_nat_factors_square cop factor
    have tab : ∀ z : Fin 3, z.val^2%3 ≠ 2 := by decide
    have notTwo := tab ⟨z%3,Nat.mod_lt _ (by decide)⟩
    have qm : q%3=2 := by omega
    have hz' := congrArg (fun n : Nat => n%3) hz
    rw [Nat.pow_mod,qm] at hz'
    exact False.elim (notTwo hz')
  · let p := T+1
    let q := (T-1)/2
    have pEq : p=T+1 := rfl
    have qEq : 2*q+1=T := by dsimp [q]; omega
    have qOdd : q%2=1 := by dsimp [q]; omega
    have cop : p.Coprime q := coprime_two_apart qOdd (Or.inr (by omega))
    have factor : u^2=q*p := by grind
    obtain ⟨z,hz⟩ := Local.coprime_nat_factors_square cop.symm factor
    exact Local.square_power_three_plus_one hz

/-- With d trailing zeros and a single nonempty run of ell ones, the lower and
shifted words cannot both be integer squares. Both lengths are unrestricted. -/
theorem single_run_excluded (d ell x y : Nat) (pos : 0<ell)
    (lower : x^2 = 3^d * repunit ell) : y^2 ≠ x^2 + repunit (d+ell) := by
  intro upper
  have unit : repunit ell%3=1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ell≠0)
    rw [repunit_succ]
    omega
  obtain ⟨r,u,rfl,usq⟩ := strip_zeros unit d x lower
  by_cases even : ell%2=0
  · have split : ell=2*(ell/2) := by omega
    have h := even_square_repunit (by omega : 0<ell/2) (split ▸ usq)
    have el : ell=2 := by omega
    subst ell
    have pow : 3^(2*r) = 9^r := Nat.pow_mul 3 2 r
    have lx : x^2=4*9^r := by rw [lower,pow,show repunit 2=4 by decide,Nat.mul_comm]
    rw [lx] at upper
    apply Digits.shifted_two_ones r (y:Int)
    have posPow : 1 ≤ 3^(2*r+2) := Nat.one_le_pow _ _ (by decide)
    simpa [repunit, Int.natCast_sub posPow] using congrArg (fun n : Nat => (n:Int)) upper
  · let h := ell/2
    have eo : ell=2*h+1 := by dsimp [h]; omega
    have rm : repunit ell%4=1 := eo ▸ repunit_mod_four_odd h
    have len : 2*r+ell = 2*(r+h)+1 := by omega
    have lm : repunit (2*r+ell)%4=1 := len ▸ repunit_mod_four_odd (r+h)
    have nine : 9^r%4=1 := by
      clear lower upper usq len lm
      induction r with
      | zero => decide
      | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    have lx : x^2%4=1 := by
      rw [lower, Nat.pow_mul, Nat.mul_mod, rm]
      change (9^r%4*1)%4=1
      rw [nine]
    have eq := congrArg (fun n : Nat => n%4) upper
    rw [Nat.pow_mod, Nat.add_mod, lx, lm] at eq
    have tab : ∀ z : Fin 4, z.val^2%4≠2 := by decide
    exact tab ⟨y%4, Nat.mod_lt _ (by decide)⟩ eq

/-- A word with digit 1 in positions d and d+a, with any positive separation a. -/
theorem two_positions_excluded (d a x y : Nat) (ha : 0<a)
    (lower : x^2 = 3^d * (1+3^a)) : y^2 ≠ x^2 + repunit (d+a+1) := by
  have unit : (1+3^a)%3=1 := by rw [Nat.add_mod, power_div_three ha]
  obtain ⟨_,u,_,sq⟩ := strip_zeros unit d x lower
  have e : a=1 := Local.square_power_three_plus_one (by simpa [Nat.add_comm] using sq)
  subst a
  exact single_run_excluded d 2 x y (by decide) lower

/-- A word with a single 1 and d trailing zeros. -/
theorem one_position_excluded (d x y : Nat) (lower : x^2=3^d) :
    y^2 ≠ x^2+repunit (d+1) := by
  apply single_run_excluded d 1 x y (by decide)
  simpa [repunit] using lower

#print axioms one_position_excluded
#print axioms two_positions_excluded
#print axioms three_ones_excluded
#print axioms single_run_excluded
end A402459.Sparse
