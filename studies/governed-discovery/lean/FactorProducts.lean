import BinaryParity

/-!
The product in OEIS A268300 and A268301 after the variable substitution x ↦ 4x.
F has the A268300 coefficients and G has the A268301 coefficients. Their Cauchy
product equals one. A factor of initial degree d changes only coefficients at
indices at least d, so finitely many factors determine any coefficient.
-/

namespace GeneralizedParity.Products

abbrev Series := Nat → Int

def delta : Series
  | 0 => 1
  | _+1 => 0

def conv (a b : Series) (n : Nat) : Int :=
  ((List.range (n+1)).map fun i => a i * b (n-i)).sum

/-- Multiply a truncated series by 1 - c x^d v(x). -/
def factor (c : Int) (d : Nat) (v a : Series) (n : Nat) : Int :=
  if d ≤ n then a n - c * conv v a (n-d) else a n

/-- The exceptional factor 1-2F and the three factors of each positive degree d.
They are 1-2·4^(d-1)x^d G, 1-4^d x^d and 1-2·4^d x^d F. -/
def product : Nat → Series → Series → Series
  | 0, F, _ => fun n => delta n - 2*F n
  | d+1, F, G =>
    factor (2*4^(d+1)) (d+1) F
      (factor (4^(d+1)) (d+1) delta
        (factor (2*4^d) (d+1) G (product d F G)))

def equation (F G : Series) : Prop := ∀ n, product n F G n = -delta n

def reciprocal (F G : Series) : Prop := ∀ n, conv F G n = delta n

private theorem factor_above (c : Int) (d : Nat) (v a : Series) (n : Nat)
    (hn : n < d) : factor c d v a n = a n := by simp [factor, show ¬d ≤ n by omega]

/-- Every longer cutoff gives exactly the same coefficient. -/
theorem product_stable (F G : Series) (n count : Nat) (h : n ≤ count) :
    product count F G n = product n F G n := by
  induction count with
  | zero =>
    have he : n=0 := by omega
    rw [he]
  | succ d ih =>
    by_cases e : n=d+1
    · rw [e]
    · rw [product]
      simp only [factor_above _ _ _ _ n (by omega : n<d+1)]
      exact ih (by omega)

theorem conv_congr_le (a b A B : Series) (n : Nat)
    (ha : ∀ i, i≤n → a i=A i) (hb : ∀ i, i≤n → b i=B i) :
    conv a b n=conv A B n := by
  unfold conv
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [ha i (by omega), hb (n-i) (by omega)]

private theorem product_change (F G A B : Series) (count : Nat) :
    ∀ n, (∀ i, i<n → F i=A i) → (∀ i, i<n → G i=B i) →
      product count F G n + 2*F n = product count A B n + 2*A n := by
  induction count with
  | zero => intro n f g; simp [product]
  | succ d ih =>
    intro n f g
    let a := product d F G
    let a' := product d A B
    have refineFactor (c : Int) (v v' u u' : Series)
        (vEq : ∀ i, i<n → v i=v' i)
        (uEq : ∀ i, i<n → u i=u' i)
        (endEq : u n+2*F n=u' n+2*A n) :
        (∀ i, i<n → factor c (d+1) v u i = factor c (d+1) v' u' i) ∧
         factor c (d+1) v u n + 2*F n = factor c (d+1) v' u' n + 2*A n := by
      constructor
      · intro i hi
        by_cases e : d+1 ≤ i
        · simp only [factor, if_pos e, uEq i hi]
          rw [conv_congr_le v u v' u' (i-(d+1)) (fun j hj => vEq j (by omega))
            (fun j hj => uEq j (by omega))]
        · simp [factor,e,uEq i hi]
      · by_cases e : d+1 ≤ n
        · simp only [factor, if_pos e]
          rw [conv_congr_le v u v' u' (n-(d+1)) (fun j hj => vEq j (by omega))
            (fun j hj => uEq j (by omega))]
          omega
        · simpa [factor,e] using endEq
    have aEq : ∀ i, i<n → a i=a' i := by
      intro i hi
      have e := ih i (fun j hj => f j (by omega)) (fun j hj => g j (by omega))
      rw [f i hi] at e
      change product d F G i=product d A B i
      omega
    have e1 := refineFactor (2*4^d) G B a a' g aEq (ih n f g)
    have e2 := refineFactor (4^(d+1)) delta delta _ _ (fun _ _ => rfl) e1.1 e1.2
    exact (refineFactor (2*4^(d+1)) F A _ _ f e2.1 e2.2).2

theorem product_congr_below (F G A B : Series) (count n : Nat)
    (f : ∀ i, i<n → F i=A i) (g : ∀ i, i<n → G i=B i) :
    product count F G n + 2*F n = product count A B n + 2*A n :=
  product_change F G A B count n f g

private theorem sum_mod_two_congr (xs : List α) (f g : α → Int)
    (h : ∀ i ∈ xs, f i%2=g i%2) : (xs.map f).sum%2=(xs.map g).sum%2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_emod, Int.add_emod (g x), h x (by simp), ih (fun i hi => h i (by simp [hi]))]

private theorem conv_initial (F G : Series) (n : Nat) :
    conv G (product 0 F G) n % 2 = G n%2 := by
  have h : conv G (product 0 F G) n % 2 = conv G delta n % 2 := by
    apply sum_mod_two_congr
    intro i hi
    rw [product, Int.mul_emod, Int.mul_emod (G i) (delta (n-i))]
    have e : (delta (n-i)-2*F (n-i))%2=delta (n-i)%2 := by omega
    rw [e]
  rw [h]
  unfold conv
  rw [List.range_succ, List.map_append, List.sum_append_int]
  have zero : ((List.range n).map (fun i => G i*delta (n-i))).sum=0 := by
    have e : (List.range n).map (fun i => G i*delta (n-i)) =
        (List.range n).map (fun _ => (0:Int)) := by
      apply List.map_congr_left
      intro i hi
      have sl := List.mem_range.mp hi
      have he : n-i=(n-i-1)+1 := by omega
      have hz : delta (n-i)=0 := by cases heq : n-i with
        | zero => omega
        | succ _ => rfl
      rw [hz, Int.mul_zero]
    rw [e]
    generalize List.range n = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [List.sum_cons] using ih
  rw [zero]
  simp [delta]

private theorem factor_mod_four (k : Int) (d : Nat) (v a : Series) (n : Nat) :
    factor (4*k) d v a n % 4 = a n%4 := by
  unfold factor
  split
  · rw [Int.mul_assoc]
    omega
  · rfl

/-- The coefficient of every positive degree of the finite product modulo four. -/
theorem product_mod_four (count n : Nat) (F G : Series) (hn : 0<count) :
    product count F G (n+1)%4 = (-2*F (n+1)-2*G n)%4 := by
  induction count with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      rw [product]
      rw [show 2*(4:Int)^1 = 4*2 by decide, factor_mod_four,
        show (4:Int)^1 = 4*1 by decide, factor_mod_four]
      simp only [Int.pow_zero, Int.mul_one, factor, if_pos (show 1≤n+1 by omega),
        Nat.add_sub_cancel]
      change ((delta (n+1)-2*F (n+1))-2*conv G (product 0 F G) n)%4=_
      rw [show delta (n+1)=0 by rfl]
      have h := conv_initial F G n
      omega
    | succ d =>
      rw [product]
      rw [show 2*(4:Int)^(d+1+1)=4*(2*4^(d+1)) by rw [Int.pow_succ]; grind, factor_mod_four,
        show (4:Int)^(d+1+1)=4*4^(d+1) by rw [Int.pow_succ]; grind, factor_mod_four,
        show 2*(4:Int)^(d+1)=4*(2*4^d) by rw [Int.pow_succ]; grind, factor_mod_four]
      exact ih (by omega)

/-- Positive-degree convolution with its index-zero term separated. -/
theorem conv_succ (F G : Series) (n : Nat) :
    conv F G (n+1) = F 0 * G (n+1) + conv (fun i => F (i+1)) G n := by
  unfold conv
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub]

theorem constants (F G : Series) (h : equation F G) (recip : reciprocal F G) :
    F 0=1 ∧ G 0=1 := by
  have f := h 0
  change 1-2*F 0= -1 at f
  have f0 : F 0=1 := by omega
  obtain g := recip 0
  simpa [conv, delta, List.range_succ, f0] using And.intro f0 g

/-- Reducing the original product modulo four relates the two normalized series
by F = 1+xG modulo two. -/
theorem shift_mod_two (F G : Series) (h : equation F G) (n : Nat) :
    F (n+1)%2=G n%2 := by
  have t := product_mod_four (n+1) n F G (by omega)
  rw [h (n+1)] at t
  change (-0:Int)%4=(-2*F (n+1)-2*G n)%4 at t
  omega

theorem inverse_square_step (F G : Series) (h : equation F G) (recip : reciprocal F G)
    (n : Nat) : G (n+1)%2=squareCoeff G 0 n %2 := by
  have hsum : conv (fun i => F (i+1)) G n % 2 = squareCoeff G 0 n % 2 := by
    unfold conv squareCoeff
    simp only [Nat.zero_add]
    apply sum_mod_two_congr
    intro i hi
    rw [Int.mul_emod, Int.mul_emod (G i), shift_mod_two F G h]
  have z := recip (n+1)
  rw [conv_succ, (constants F G h recip).1, Int.one_mul] at z
  change G (n+1) + conv _ G n = 0 at z
  omega

/-- The A268301 coefficients of every integer solution of the normalized
OEIS product have odd coefficients exactly at one less than powers of two. -/
theorem a268301_parity (F G : Series) (h : equation F G) (recip : reciprocal F G) (n : Nat) :
    G n%2=1 ↔ ∃ k : Nat, n+1=2^k := by
  apply parity_of_square G _ (inverse_square_step F G h recip)
  rw [(constants F G h recip).2]; decide

/-- The reciprocal A268300 has an odd constant and odd coefficients exactly
at positive indices that are powers of two. -/
theorem a268300_parity (F G : Series) (h : equation F G) (recip : reciprocal F G) (n : Nat) :
    F n%2=1 ↔ n=0 ∨ ∃ k : Nat, n=2^k := by
  cases n with
  | zero => simp [(constants F G h recip).1]
  | succ n =>
    rw [shift_mod_two F G h, a268301_parity F G h recip]
    simp

end GeneralizedParity.Products
