import BinaryParity

/-!
Paul D. Hanna's OEIS A222013 and A222014. Their integer generating functions are
sums of factorial-weighted quotients. A222013 records the parity argument of
Lien-Hung Su (2026). The Omega Institute also published proofs for both sequences.
This file verifies the full coefficient reduction for both
source equations, including their different numerator and denominator powers.

https://oeis.org/A222013
https://oeis.org/A222014
https://doi.org/10.5281/zenodo.23760779
https://www.trureturing.org/research/oeis-a222013-factorial-product-sum-catalan-parity/
https://www.trureturing.org/research/oeis-a222014-factorial-square-exponent-sum-parity/
-/

namespace GeneralizedParity.FactorialExamples

abbrev Series := Nat → Int

def one : Series
  | 0 => 1
  | _+1 => 0

def product (a b : Series) (n : Nat) : Int :=
  ((List.range (n+1)).map fun i => a i * b (n-i)).sum

def power (a : Series) : Nat → Series
  | 0 => one
  | 1 => a
  | n+2 => product a (power a (n+1))

/-- Division by the series 1+xD, calculated over integers, one degree at a time. -/
def divideUnit (numerator D : Series) : Nat → Int
  | 0 => numerator 0
  | n+1 => numerator (n+1) - product D
      (fun j => if _h : j ≤ n then divideUnit numerator D j else 0) n
termination_by n => n
decreasing_by omega

private theorem product_congr {a b c d : Series} {n : Nat}
    (left : ∀ j ≤ n, a j=c j) (right : ∀ j ≤ n, b j=d j) : product a b n=product c d n := by
  unfold product
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [left i (by omega), right (n-i) (by omega)]

theorem divideUnit_zero (num D : Series) : divideUnit num D 0=num 0 := by
  rw [divideUnit]

theorem divideUnit_step (num D : Series) (n : Nat) :
    divideUnit num D (n+1)=num (n+1)-product D (divideUnit num D) n := by
  rw [divideUnit]
  congr 1
  apply product_congr (fun _ _ => rfl)
  intro j hj
  simp [hj]

/-- The two functions supply the powers of A in the numerator and in factor k
of the denominator of the m-th summand, respectively. -/
structure Exponents where
  numerator : Nat → Nat
  denominator : Nat → Nat → Nat

def exponents222013 : Exponents := ⟨fun m => m*(m+1)/2, fun _ k => k⟩
def exponents222014 : Exponents := ⟨fun m => m^2, fun m _ => m⟩

/-- After k factors, the denominator is the product over j=1,...,k of
1 + j x A^(D(m,j)). -/
def quotient (e : Exponents) (a : Series) (m : Nat) : Nat → Series
  | 0 => power a (e.numerator m)
  | k+1 => divideUnit (quotient e a m k)
      (fun j => ((k+1 : Nat) : Int) * power a (e.denominator m (k+1)) j)

def factorial : Nat → Int
  | 0 => 1
  | m+1 => ((m+1 : Nat) : Int) * factorial m

/-- Coefficient of degree n in the source's infinite sum. The shift x^m
makes its m-th summand zero for m>n. -/
def rhs (e : Exponents) (a : Series) (n : Nat) : Int :=
  ((List.range (n+1)).map fun m => factorial m * quotient e a m m (n-m)).sum

def SourceEquation (e : Exponents) (a : Series) : Prop := ∀ n, a n=rhs e a n

private theorem factorial_even (m : Nat) : factorial (m+2) % 2 = 0 := by
  induction m with
  | zero => decide
  | succ m ih => rw [factorial, Int.mul_emod, ih]; simp

private theorem sum_mod_congr (xs : List α) (f g : α → Int)
    (h : ∀ i ∈ xs, f i%2=g i%2) : (xs.map f).sum%2=(xs.map g).sum%2 := by
  induction xs with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_emod, Int.add_emod (g i), h i (by simp)]
    rw [ih (fun j hj => h j (by simp [hj]))]

private theorem sum_even (xs : List α) (f : α → Int) (h : ∀ i, f i%2=0) :
    (xs.map f).sum%2=0 := by
  induction xs with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,List.sum_cons,Int.add_emod,h i,ih]; decide

private theorem head_quotients {e : Exponents} (h0 : e.numerator 0=0)
    (h1 : e.numerator 1=1) (d1 : e.denominator 1 1=1) (a : Series) :
    quotient e a 0 0=one ∧ quotient e a 1 1=divideUnit a a := by
  constructor
  · simp [quotient,h0,power]
  · simp [quotient,h1,d1,power]

private theorem rhs_succ_mod {e : Exponents} {a : Series}
    (q0 : quotient e a 0 0=one) (q1 : quotient e a 1 1=divideUnit a a) (n : Nat) :
    rhs e a (n+1)%2=divideUnit a a n%2 := by
  have tail := sum_even (List.range n)
    (fun i => factorial (i+2) * quotient e a (i+2) (i+2) (n+1-(i+2)))
    (fun i => by rw [Int.mul_emod, factorial_even]; simp)
  unfold rhs
  rw [List.range_succ_eq_map, List.range_succ_eq_map (n := n)]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    Nat.succ_eq_add_one, Nat.sub_zero, Nat.add_sub_cancel, q0, q1, one,
    show factorial 0=1 from rfl, show factorial 1=1 from rfl, Int.one_mul, Int.zero_add]
  rw [Int.add_emod,tail]
  omega

private theorem square_step (a : Series) (n : Nat) :
    squareCoeff a 0 (n+1) = product a (fun j => a (j+1)) n + a (n+1)*a 0 := by
  unfold squareCoeff product
  rw [List.range_succ,List.map_append,List.sum_append_int]
  simp only [Nat.zero_add, Nat.sub_self, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.add_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega]

/-- Only the numerator exponents at m=0,1 and the first denominator exponent
affect parity. All other exponents in the original integer equation are arbitrary. -/
theorem factorial_exponent_parity {e : Exponents} (h0 : e.numerator 0=0)
    (h1 : e.numerator 1=1) (d1 : e.denominator 1 1=1) {a : Series}
    (source : SourceEquation e a) (n : Nat) : a n%2=1 ↔ ∃ k : Nat, n+1=2^k := by
  obtain ⟨q0,q1⟩ := head_quotients h0 h1 d1 a
  have initial : a 0=1 := by
    have z := source 0
    simpa [rhs,List.range_succ,q0,one,factorial] using z
  have shifted (m : Nat) : a (m+1)%2=divideUnit a a m%2 := by
    rw [source (m+1)]
    exact rhs_succ_mod q0 q1 m
  apply parity_of_square
  · rw [initial]; decide
  · intro m
    rw [shifted]
    cases m with
    | zero => simp [divideUnit_zero,squareCoeff,List.range_succ,initial]
    | succ m =>
      have conv := sum_mod_congr (List.range (m+1))
        (fun i => a i * divideUnit a a (m-i)) (fun i => a i * a (m-i+1))
        (fun i _ => by rw [Int.mul_emod, Int.mul_emod (a i) (a _), shifted])
      change product a (divideUnit a a) m%2 = product a (fun j => a (j+1)) m%2 at conv
      rw [divideUnit_step, square_step, initial,Int.mul_one]
      omega

theorem a222013_parity {a : Series} (s : SourceEquation exponents222013 a) (n : Nat) :
    a n%2=1 ↔ ∃ k : Nat, n+1=2^k := factorial_exponent_parity rfl rfl rfl s n

theorem a222014_parity {a : Series} (s : SourceEquation exponents222014 a) (n : Nat) :
    a n%2=1 ↔ ∃ k : Nat, n+1=2^k := factorial_exponent_parity rfl rfl rfl s n

private theorem divide_congr {a b c d : Series} {n : Nat}
    (num : ∀ j ≤ n, a j=b j) (den : ∀ j ≤ n, c j=d j) :
    divideUnit a c n=divideUnit b d n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [divideUnit_zero,divideUnit_zero,num 0 (by omega)]
    | succ n =>
      rw [divideUnit_step,divideUnit_step,num (n+1) (by omega)]
      congr 1
      apply product_congr (fun j hj => den j (by omega))
      intro j hj
      exact ih j (by omega) (fun t ht => num t (by omega)) (fun t ht => den t (by omega))

private theorem power_congr {a b : Series} {n : Nat} (h : ∀ j ≤ n, a j=b j) :
    ∀ t j : Nat, j ≤ n → power a t j = power b t j
  | 0, _, _ => rfl
  | 1, j, hj => h j hj
  | t+2, j, hj => product_congr (fun i hi => h i (by omega))
      (fun i hi => power_congr h (t+1) i (by omega))

private theorem quotient_congr (e : Exponents) {a b : Series} (m : Nat) {n : Nat}
    (h : ∀ j ≤ n, a j=b j) : ∀ k j : Nat, j ≤ n → quotient e a m k j=quotient e b m k j
  | 0, j, hj => power_congr h _ j hj
  | k+1, _j, _hj => divide_congr
      (fun i hi => quotient_congr e m h k i (by omega))
      (fun i hi => congrArg (fun z => ((k+1 : Nat):Int)*z) (power_congr h _ i (by omega)))

private theorem rhs_uses_lower (e : Exponents) (h0 : e.numerator 0=0) {a b : Series}
    (n : Nat) (agree : ∀ j < n, a j=b j) : rhs e a n=rhs e b n := by
  unfold rhs
  congr 1
  apply List.map_congr_left
  intro m hm
  have := List.mem_range.mp hm
  cases m with
  | zero => simp [quotient,power,h0]
  | succ m =>
    congr 1
    exact quotient_congr e (m+1) (fun i hi => agree i (by omega))
      (m+1) (n-(m+1)) (Nat.le_refl _)

/-- The integer coefficients obtained from the source by degree recursion. -/
def coefficients (e : Exponents) (n : Nat) : Int :=
  rhs e (fun j => if _h : j<n then coefficients e j else 0) n
termination_by n
decreasing_by omega

theorem coefficients_source (e : Exponents) (h0 : e.numerator 0=0) :
    SourceEquation e (coefficients e) := by
  intro n
  rw [coefficients]
  exact rhs_uses_lower e h0 n (fun j hj => by simp [hj])

theorem source_iff_unique (e : Exponents) (h0 : e.numerator 0=0) (a : Series) :
    SourceEquation e a ↔ a=coefficients e := by
  constructor
  · intro eq
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [eq n, coefficients_source e h0 n]
      exact rhs_uses_lower e h0 n ih
  · rintro rfl
    exact coefficients_source e h0

abbrev a222013 : Series := coefficients exponents222013
abbrev a222014 : Series := coefficients exponents222014

theorem constructed_a222013_parity (n : Nat) : a222013 n % 2=1 ↔ ∃ k, n+1=2^k :=
  a222013_parity (coefficients_source _ rfl) n

theorem constructed_a222014_parity (n : Nat) : a222014 n % 2=1 ↔ ∃ k, n+1=2^k :=
  a222014_parity (coefficients_source _ rfl) n

/-- Term-by-term checks against the two OEIS entries, starting at index zero. -/
theorem a222013_first_terms : (List.range 7).map a222013 = [1,1,2,7,32,172,1038] := by cbv

theorem a222014_first_terms : (List.range 7).map a222014 = [1,1,2,9,54,392,3264] := by cbv

#print axioms factorial_exponent_parity
#print axioms a222013_first_terms
#print axioms a222014_first_terms
#print axioms source_iff_unique
#print axioms constructed_a222013_parity
#print axioms constructed_a222014_parity
#print axioms divideUnit_step
#print axioms a222013_parity
#print axioms a222014_parity

end GeneralizedParity.FactorialExamples
