import ThetaExistence

/-!
# The normalized Euler products modulo sixteen

Put H = F + xG. Since FG = 1, multiplication of the two factors
(1 − 2F)(1 − 2xG) gives 1 − 2H + 4x exactly. The remaining factors
with a coefficient nonzero modulo sixteen are 1 − 4x, 1 − 8xF and
1 − 8x²G. The last two have product 1 − 8xH modulo sixteen.
Multiplication therefore leaves 1 − 2H modulo sixteen. The original
Euler equation sets this equal to −1, giving H = 1 modulo eight.
Multiplying H by G gives 1 + xG² exactly. Together these identities
yield the Catalan recurrence for G modulo eight, degree by degree.
-/

namespace GeneralizedParity.Products

private theorem conv_other_end (F G : Series) (n : Nat) :
    conv F G (n+1) = F (n+1)*G 0 + conv F (fun i => G (i+1)) n := by
  unfold conv
  rw [List.range_succ, List.map_append, List.sum_append_int]
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Int.add_zero,
    Nat.sub_self, Int.add_comm _ (F (n+1)*G 0)]
  congr 1
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [show n+1-i=(n-i)+1 by omega]

theorem conv_comm (F G : Series) (n : Nat) : conv F G n = conv G F n := by
  induction n generalizing F G with
  | zero => simp [conv, Int.mul_comm]
  | succ n ih => rw [conv_succ F G, conv_other_end G F, ih, Int.mul_comm (F 0)]

private theorem conv_unit (F : Series) (n : Nat) : conv F delta n = F n := by
  have cz (t : Nat) : conv F (fun _ => 0) t = 0 := by
    unfold conv
    generalize List.range (t+1) = xs
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, Int.mul_zero, Int.zero_add] at *
      exact ih
  cases n with
  | zero => simp [conv,delta]
  | succ n =>
    rw [conv_other_end]
    change F (n+1)*1 + conv F (fun _ => 0) n = _
    simp [cz]

private theorem conv_linear (a b c : Series) (k : Int) (n : Nat) :
    conv a (fun i => b i-k*c i) n = conv a b n - k*conv a c n := by
  unfold conv
  generalize List.range (n+1) = xs
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

private theorem sum_congr_mod (xs : List α) (f g : α → Int) (m : Int)
    (e : ∀ i ∈ xs, f i%m=g i%m) : (xs.map f).sum%m=(xs.map g).sum%m := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_emod, Int.add_emod (g x), e x (by simp), ih (fun i hi => e i (by simp [hi]))]

theorem conv_congr_mod (a b c d : Series) (n : Nat) (m : Int)
    (h : ∀ i, i≤n → a i%m=c i%m) (k : ∀ i, i≤n → b i%m=d i%m) :
    conv a b n %m = conv c d n %m := by
  apply sum_congr_mod
  intro i hi
  have := List.mem_range.mp hi
  rw [Int.mul_emod, Int.mul_emod (c i), h i (by omega), k (n-i) (by omega)]

private theorem factor_multiple (m k : Int) (d : Nat) (v u : Series) (n : Nat) :
    factor (m*k) d v u n % m = u n % m := by
  unfold factor
  split
  · rw [Int.mul_assoc, Int.sub_emod, Int.mul_emod_right]
    simp
  · rfl

private theorem factor_self (m : Int) (d : Nat) (v u : Series) (n : Nat) :
    factor m d v u n % m = u n % m := by
  simpa only [Int.mul_one] using factor_multiple m 1 d v u n

private def first (F G : Series) := factor 2 1 G (product 0 F G)
private def second (F G : Series) := factor 4 1 delta (first F G)

private theorem first_at (F G : Series) (recip : reciprocal F G) (n : Nat) :
    first F G (n+1) = -2*F (n+1) - 2*G n + 4*delta n := by
  have h : conv G (product 0 F G) n = G n - 2*delta n := by
    change conv G (fun i => delta i-2*F i) n=_
    rw [conv_linear, conv_unit, conv_comm G F, recip]
  unfold first
  rw [factor, if_pos (show 1 ≤ n+1 by omega), Nat.add_sub_cancel, h]
  change 0-2*F (n+1)-2*(G n-2*delta n)=_
  omega

private theorem second_at (F G : Series) (recip : reciprocal F G) (n : Nat) :
    second F G (n+1) = -2*F (n+1) - 2*G n + 4*delta n - 4*first F G n := by
  unfold second
  rw [factor, if_pos (show 1≤n+1 by omega), Nat.add_sub_cancel, conv_comm delta,
    conv_unit, first_at F G recip]

private theorem second_mod_two (F G : Series) (n : Nat) : second F G n %2 = delta n %2 := by
  unfold second first
  rw [show (4:Int)=2*2 by decide, factor_multiple, factor_self]
  change (delta n-2*F n)%2=_
  omega

private theorem product_one_mod (F G : Series) (r : reciprocal F G) (n : Nat) :
    product 1 F G (n+1) % 16 =
      (-2*F (n+1)-2*G n+4*delta n-4*first F G n-8*F n)%16 := by
  change factor 8 1 F (second F G) (n+1) %16 = _
  rw [factor, if_pos (show 1≤n+1 by omega), Nat.add_sub_cancel, second_at _ _ r]
  have c := conv_congr_mod F (second F G) F delta n 2 (fun _ _ => rfl)
    (fun i _ => second_mod_two F G i)
  rw [conv_unit] at c
  omega

private theorem product_one_even (F G : Series) (n : Nat) :
    product 1 F G n%2=delta n%2 := by
  change factor 8 1 F (second F G) n %2=_
  rw [show (8:Int)=2*4 by decide, factor_multiple]
  exact second_mod_two F G n

private theorem product_two_mod (F G : Series) (r : reciprocal F G) (n : Nat) :
    product 2 F G (n+2) %16 = (-2*F (n+2)-2*G (n+1))%16 := by
  change factor 32 2 F (factor 16 2 delta (factor 8 2 G (product 1 F G))) (n+2) %16 = _
  rw [show (32:Int)=16*2 by decide, factor_multiple, factor_self]
  rw [factor, if_pos (show 2≤n+2 by omega), Nat.add_sub_cancel]
  have c := conv_congr_mod G (product 1 F G) G delta n 2 (fun _ _ => rfl)
    (fun i _ => product_one_even F G i)
  rw [conv_unit] at c
  have b := product_one_mod F G r (n+1)
  rw [first_at _ _ r n] at b
  change product 1 F G (n+2)%16 =
    (-2 * F (n+2) - 2*G (n+1) + 4*0 - 4*(-2*F (n+1) - 2*G n + 4*delta n) - 8*F (n+1))%16 at b
  omega

private theorem count_ge_two (F G : Series) (i d : Nat) (hd : 2≤d) :
    product d F G i %16 = product 2 F G i %16 := by
  obtain ⟨k, rfl⟩ : ∃ k, d=k+2 := ⟨d-2, by omega⟩
  clear hd
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [product]
    have c : (4:Int)^(k+2) = 16*4^k := by rw [Int.pow_add]; grind
    rw [show 2*(4:Int)^(k+2+1) = 16*(8*4^k) by rw [Int.pow_succ,c]; grind, factor_multiple,
        show (4:Int)^(k+2+1) = 16*(4*4^k) by rw [Int.pow_succ,c]; grind, factor_multiple,
        show 2*(4:Int)^(k+2)=16*(2*4^k) by rw [c]; grind, factor_multiple]
    exact ih

/-- For the OEIS product, the reciprocal series satisfy F+xG=1 modulo 8. -/
theorem theta_shift_mod_eight (n : Nat) : (thetaF (n+1) + thetaG n)%8=0 := by
  cases n with
  | zero =>
    have e := product_one_mod thetaF thetaG theta_reciprocal 0
    have i : first thetaF thetaG 0 = -1 := by
      change 1-2*thetaF 0= -1
      rw [theta_zero.1]; decide
    rw [theta_equation 1, i, theta_zero.1] at e
    change (-0:Int)%16 = (-2*thetaF 1 - 2*thetaG 0 + 4*1 - 4*(-1)-8*1)%16 at e
    have h : (16:Int) ∣ (-2*thetaF 1 - 2*thetaG 0 + 4*1 - 4*(-1)-8*1) :=
      Int.dvd_of_emod_eq_zero e.symm
    obtain ⟨k, hk⟩ := h
    apply Int.emod_eq_zero_of_dvd
    exact ⟨-k, by change thetaF 1 + thetaG 0 = 8 * -k; grind⟩
  | succ n =>
    have e := (count_ge_two thetaF thetaG (n+2) (n+2) (by omega)).trans
      (product_two_mod thetaF thetaG theta_reciprocal n)
    rw [theta_equation (n+2)] at e
    change (-0:Int)%16 = _ at e
    have h : (16:Int) ∣ (-2*thetaF (n+2) - 2*thetaG (n+1)) :=
      Int.dvd_of_emod_eq_zero e.symm
    obtain ⟨k, hk⟩ := h
    apply Int.emod_eq_zero_of_dvd
    exact ⟨-k, by change thetaF (n+2) + thetaG (n+1) = 8 * -k; grind⟩

/-- Every coefficient of A268301 satisfies the Catalan recurrence modulo 8. -/
theorem theta_square_mod_eight (n : Nat) :
    thetaG (n+1)%8=conv thetaG thetaG n %8 := by
  have e := theta_reciprocal (n+1)
  rw [conv_succ, theta_zero.1, Int.one_mul] at e
  change thetaG (n+1)+conv (fun i => thetaF (i+1)) thetaG n=0 at e
  have c := conv_congr_mod (fun i => thetaF (i+1)) thetaG (fun i => -thetaG i) thetaG n 8
    (fun i _ => by have h := theta_shift_mod_eight i; omega) (fun _ _ => rfl)
  have neg : conv (fun i => -thetaG i) thetaG n = -conv thetaG thetaG n := by
    unfold conv
    generalize List.range (n+1) = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons] at *
      rw [ih]; grind
  rw [neg] at c
  omega

/-- The first coefficient witnesses sharpness of the uniform modulus 8 for each series. -/
theorem theta_first_coeffs : thetaF 1 = 7 ∧ thetaG 1 = -7 := by
  have e := theta_equation 1
  have r := theta_reciprocal 1
  simp [product, factor, conv, delta, theta_zero.1, theta_zero.2] at e
  change conv thetaF thetaG 1 = 0 at r
  rw [conv_succ, theta_zero.1, Int.one_mul] at r
  change thetaG 1 + (thetaF 1 * thetaG 0 + 0) = 0 at r
  rw [theta_zero.2, Int.mul_one] at r
  constructor <;> omega

end GeneralizedParity.Products
