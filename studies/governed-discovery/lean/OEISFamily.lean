import BinaryParity

/-!
# Three signed-square sequences of Paul D. Hanna

The family parameter is the weight on an odd-degree coefficient of the
square of the preceding series. The even-degree weight is one. The original
generating equations appear in the final characterizations, including the
factor of two in A368634.

Sources: https://oeis.org/A368633, https://oeis.org/A368634,
https://oeis.org/A368635.
-/

namespace GeneralizedParity

private theorem sum_scale (s : Int) (xs : List α) (f : α → Int) :
    (xs.map fun i => s * f i).sum = s * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, Int.mul_add, ih]

/-- Substituting c·x for x in a series multiplies its square's degree-n
coefficient by c^n. -/
theorem squareCoeff_scale (a : Nat → Int) (c : Int) (n : Nat) :
    squareCoeff (fun i => c^i * a i) 0 n = c^n * squareCoeff a 0 n := by
  unfold squareCoeff
  simp only [Nat.zero_add]
  rw [← sum_scale]
  congr 1
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp hi
  have powers : c^i*c^(n-i)=c^n := by
    rw [← Int.pow_add, show i+(n-i)=n by omega]
  grind

/-- Coefficient of x^n in A(-x)^2. -/
def reflectedSquare (a : Nat → Int) (n : Nat) : Int :=
  squareCoeff (fun i => (-1:Int)^i * a i) 0 n

private theorem convolution_congr (a b : Nat → Int) (n : Nat)
    (h : ∀ i, i ≤ n → a i = b i) : squareCoeff a 0 n = squareCoeff b 0 n := by
  unfold squareCoeff
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp only [Nat.zero_add]
  rw [h i (by omega), h (n-i) (by omega)]

/-- Integer coefficients for every integer weight, obtained recursively
from the convolution at previous indices. -/
def familyCoeff (t : Int) : Nat → Int
  | 0 => 1
  | n+1 => (if n%2=0 then 1 else t) *
      squareCoeff (fun i => if _h : i ≤ n then familyCoeff t i else 0) 0 n
termination_by n => n
decreasing_by omega

theorem family_zero (t : Int) : familyCoeff t 0 = 1 := by
  rw [familyCoeff]

theorem family_step (t : Int) (n : Nat) :
    familyCoeff t (n+1) = (if n%2=0 then 1 else t) * squareCoeff (familyCoeff t) 0 n := by
  rw [familyCoeff]
  congr 1
  apply convolution_congr
  intro i hi
  simp [hi]

private theorem signed_step (t z : Int) (a : Nat → Int) (n : Nat) :
    (2*z = (t+1)*squareCoeff a 0 n - (t-1)*reflectedSquare a n) ↔
      z=(if n%2=0 then 1 else t)*squareCoeff a 0 n := by
  rw [reflectedSquare, squareCoeff_scale]
  have even_pow (m : Nat) : (-1:Int)^(2*m) = 1 := by rw [Int.pow_mul, show (-1:Int)^2=1 by decide, Int.one_pow]
  obtain ⟨m, hm|hm⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2, by omega⟩
  · rw [hm, even_pow, if_pos (show (2*m)%2=0 by omega)]
    simp only [Int.one_mul]
    constructor <;> intro h <;> grind
  · rw [hm, Int.pow_succ, even_pow, if_neg (show (2*m+1)%2≠0 by omega)]
    constructor <;> intro h <;> grind

/-- Coefficient version of 2(A-1)=x((t+1)A(x)^2-(t-1)A(-x)^2). -/
def IsSignedFamily (t : Int) (a : Nat → Int) : Prop :=
  a 0=1 ∧ ∀ n, 2*a (n+1) = (t+1)*squareCoeff a 0 n - (t-1)*reflectedSquare a n

theorem family_equation (t : Int) : IsSignedFamily t (familyCoeff t) :=
  ⟨family_zero t, fun n => (signed_step ..).mpr (family_step t n)⟩

/-- The usual power-series equation uniquely specifies the construction. -/
theorem signed_family_iff (t : Int) (a : Nat → Int) :
    IsSignedFamily t a ↔ a=familyCoeff t := by
  constructor
  · rintro ⟨ha, hs⟩
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact ha.trans (family_zero _).symm
      | succ j =>
        rw [(signed_step ..).mp (hs j), family_step, convolution_congr a (familyCoeff t) j
          (fun i hi => ih i (by omega))]
  · rintro rfl
    exact family_equation t

theorem family_parity (t : Int) (n : Nat) :
    familyCoeff t n % 2=1 ↔ ∃ k : Nat, n+1=2^k := by
  apply parity_of_square
  · rw [family_zero]; decide
  · intro j
    rw [family_step]
    split
    · simp
    · rename_i hodd
      have hj : j=2*(j/2)+1 := by omega
      have hs : squareCoeff (familyCoeff t) 0 j % 2=0 := by
        conv => lhs; rw [hj]
        exact square_odd _ _ _
      rw [Int.mul_emod, hs]
      simp

abbrev a368633 := familyCoeff 3
abbrev a368634 := familyCoeff 2
abbrev a368635 := familyCoeff 5

/-- Original A368633 equation and uniqueness. -/
theorem a368633_iff (a : Nat → Int) :
    (a 0=1 ∧ ∀ n, a (n+1) = 2*squareCoeff a 0 n - reflectedSquare a n) ↔
      a=a368633 := by
  rw [← signed_family_iff]
  unfold IsSignedFamily
  constructor <;> rintro ⟨h,hs⟩ <;> refine ⟨h, fun n => ?_⟩ <;> have hn := hs n <;> omega

/-- Original A368634 equation after multiplying both sides by two. -/
theorem a368634_iff (a : Nat → Int) :
    (a 0=1 ∧ ∀ n, 2*a (n+1) = 3*squareCoeff a 0 n - reflectedSquare a n) ↔
      a=a368634 := by
  rw [← signed_family_iff]
  unfold IsSignedFamily
  constructor <;> rintro ⟨h,hs⟩ <;> refine ⟨h, fun n => ?_⟩ <;> have hn := hs n <;> omega

/-- Original A368635 equation and uniqueness. -/
theorem a368635_iff (a : Nat → Int) :
    (a 0=1 ∧ ∀ n, a (n+1) = 3*squareCoeff a 0 n - 2*reflectedSquare a n) ↔
      a=a368635 := by
  rw [← signed_family_iff]
  unfold IsSignedFamily
  constructor <;> rintro ⟨h,hs⟩ <;> refine ⟨h, fun n => ?_⟩ <;> have hn := hs n <;> omega

theorem a368633_parity (n : Nat) : a368633 n % 2=1 ↔ ∃ k : Nat, n+1=2^k :=
  family_parity 3 n

theorem a368634_parity (n : Nat) : a368634 n % 2=1 ↔ ∃ k : Nat, n+1=2^k :=
  family_parity 2 n

theorem a368635_parity (n : Nat) : a368635 n % 2=1 ↔ ∃ k : Nat, n+1=2^k :=
  family_parity 5 n

end GeneralizedParity
