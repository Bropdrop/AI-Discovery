import Std

namespace A402459.Digits

/-- The quadratic form used in the integral descent. -/
def norm (a b : Int) : Int := a*a + 2*(b*b)

private theorem norm_mod (a b m : Int) :
    norm a b % m = norm (a%m) (b%m) % m := by
  have mul (x y x' y' : Int) (hx : x%m=x'%m) (hy : y%m=y'%m) :
      (x*y)%m = (x'*y')%m := by
    rw [Int.mul_emod, Int.mul_emod x' y', hx, hy]
  have s (x : Int) : x*x%m=(x%m)*(x%m)%m :=
    mul _ _ _ _ (Int.emod_emod _ _).symm (Int.emod_emod _ _).symm
  unfold norm
  rw [Int.add_emod, Int.add_emod ((a%m)*(a%m)), s a,
    mul 2 (b*b) 2 ((b%m)*(b%m)) rfl (s b)]

private def remFin (a : Int) (m : Nat) (hm : 0 < m) : Fin m :=
  ⟨(a % (m:Int)).toNat, by
    have := Int.emod_lt_of_pos a (show 0 < (m:Int) by omega)
    omega⟩

private theorem remFin_val (a : Int) (m : Nat) (hm : 0 < m) :
    ((remFin a m hm).val : Int) = a % (m:Int) := by
  change (((a % (m:Int)).toNat : Nat) : Int) = _
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem b_even (a b : Int) (r : Nat)
    (h : norm a b = 17 * 9^r) : b % 2 = 0 := by
  have powr : (9:Int)^r % 8 = 1 := by
    clear h
    induction r with
    | zero => decide
    | succ n ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide
  have he : norm a b % 8 = 1 := by rw [h, Int.mul_emod, powr]; decide
  have all : ∀ x y : Fin 8, norm x.val y.val % 8 = 1 → (y.val : Int)%2=0 := by decide
  have ht := all (remFin a 8 (by decide)) (remFin b 8 (by decide))
  simp only [remFin_val] at ht
  rw [norm_mod] at he
  have := ht he
  omega

private theorem orientations (a b : Int) (h : norm a b % 9 = 0)
    (hp : a % 3 ≠ 0 ∨ b % 3 ≠ 0) :
    (4*b-a)%9 = 0 ∨ (4*(-b)-a)%9=0 := by
  have all : ∀ x y : Fin 9, norm x.val y.val % 9 = 0 →
      ((x.val:Int)%3 ≠ 0 ∨ (y.val:Int)%3 ≠ 0) →
      (4*(y.val:Int)-x.val)%9=0 ∨ (4*(-(y.val:Int))-x.val)%9=0 := by decide
  have ht := all (remFin a 9 (by decide)) (remFin b 9 (by decide))
  simp only [remFin_val] at ht
  rw [norm_mod] at h
  have ho := ht h (by omega)
  omega

private theorem base (a b : Int) (hn : norm a b = 17) :
    a % 8 = 3 ∨ a % 8 = 5 := by
  unfold norm at hn
  have sa := Int.sq_nonneg a
  have sb := Int.sq_nonneg b
  have ab : -5 < a ∧ a < 5 := by
    apply Classical.byContradiction
    intro bad
    have pos : 0 ≤ (a-5)*(a+5) := by
      by_cases h : a < 5
      · apply Int.mul_nonneg_of_nonpos_of_nonpos <;> omega
      · apply Int.mul_nonneg <;> omega
    grind
  have bb : -3 < b ∧ b < 3 := by
    apply Classical.byContradiction
    intro bad
    have pos : 0 ≤ (b-3)*(b+3) := by
      by_cases h : b < 3
      · apply Int.mul_nonneg_of_nonpos_of_nonpos <;> omega
      · apply Int.mul_nonneg <;> omega
    grind
  have ha : a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha with h|h|h|h|h|h|h|h|h <;> subst a <;>
    rcases hb with h|h|h|h|h <;> subst b <;> revert hn <;> decide

/-- Primitive representations of 17·9^r by a²+2b² always have
real coordinate congruent to 3 or 5 modulo eight. -/
theorem primitive_norm (r : Nat) (a b : Int) (hn : norm a b = 17*9^r)
    (hp : a % 3 ≠ 0 ∨ b % 3 ≠ 0) : a%8=3 ∨ a%8=5 := by
  induction r generalizing a b with
  | zero => apply base a b; simpa using hn
  | succ r ih =>
    have hn9 : norm a b % 9 = 0 := by
      rw [hn, Int.pow_succ, ← Int.mul_assoc, Int.mul_emod_left]
    have ho := orientations a b hn9 hp
    have descend (c : Int) (hc : norm a c = 17*9^(r+1))
        (hpc : a % 3 ≠ 0 ∨ c % 3 ≠ 0) (ha : (4*c-a)%9=0) :
        a%8=3 ∨ a%8=5 := by
      let u := (4*c-a)/9
      let v := (-2*a-c)/9
      have huv : 9*u=4*c-a ∧ 9*v = -2*a-c := by
        dsimp [u,v]
        omega
      have ra : a = -u-4*v := by omega
      have rb : c = 2*u-v := by omega
      have nr : norm a c = 9*norm u v := by
        rw [ra,rb]
        unfold norm
        grind
      have nz : norm u v = 17*9^r := by
        rw [Int.pow_succ, ← Int.mul_assoc] at hc
        omega
      have pr : u%3 ≠ 0 ∨ v%3 ≠ 0 := by omega
      have hu := ih u v nz pr
      have he := b_even a c (r+1) hc
      omega
    rcases ho with h | h
    · exact descend b hn hp h
    · apply descend (-b) _ (by omega) h
      have hsame : norm a (-b) = norm a b := by unfold norm; grind
      rwa [hsame]

/-- The shifted ternary word with initial digits 11 and 2r trailing zeros
cannot be square, for any nonnegative r. -/
theorem two_ones (r : Nat) (y : Int) : 1 + 2*y^2 ≠ 17*9^r := by
  intro eq
  have h := primitive_norm r 1 y (by unfold norm; grind) (Or.inl (by decide))
  omega

/-- Digits 11 followed by 2r zeros give 4·9^r. Adding the repunit for
the full word length 2r+2 never gives a square. -/
theorem shifted_two_ones (r : Nat) (y : Int) :
    y^2 ≠ 4*(9:Int)^r + (3^(2*r+2)-1)/2 := by
  intro h
  have p : (3:Int)^(2*r+2) = 9^r * 9 := by
    rw [Int.pow_add, Int.pow_mul]; rfl
  have odd : (9:Int)^r % 2 = 1 := by
    clear h p
    induction r with
    | zero => decide
    | succ r ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide
  rw [p] at h
  apply two_ones r y
  omega

end A402459.Digits
