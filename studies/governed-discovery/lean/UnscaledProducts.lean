import Std

/-!
# Integrality of the paired Euler products for A268300 and A268301

For a coefficient ring R, U + q/U = S is the symmetric series in the source
variable q. The auxiliary product has exceptional factor 1 + kS + k²q.
At each d ≥ 1 we multiply by (1 − qᵈ)(1 + kqᵈS + k²q^(2d+1)).
We keep the exceptional factor separate. Every degree-n correction to it
uses only coefficients of S below degree n.
-/

namespace GeneralizedParity.Unscaled

abbrev Seq (R : Type) := Nat → R

def unit [OfNat R 0] [OfNat R 1] (n : Nat) : R := if n=0 then 1 else 0

def shift [OfNat R 0] (d : Nat) (a : Seq R) (n : Nat) : R :=
  if d≤n then a (n-d) else 0

def conv [OfNat R 0] [Add R] [Mul R] (a b : Seq R) (n : Nat) : R :=
  ((List.range (n+1)).map fun i => a i * b (n-i)).sum

section Products

variable [OfNat R 0] [OfNat R 1] [Add R] [Sub R] [Mul R]

def initial (k : R) (S : Seq R) (n : Nat) : R :=
  unit n + k*S n + (if n=1 then k*k else 0)

/-- The stage before multiplying by the positive-degree paired factor. -/
def euler (d : Nat) (a : Seq R) (n : Nat) : R := a n - shift d a n

/-- The coefficient change beyond the exceptional factor, through degree group `d`. -/
def correction (k : R) (S : Seq R) : Nat → Seq R
  | 0 => fun _ => 0
  | d+1 =>
    let c := correction k S d
    let a := fun i => initial k S i + c i
    let b := euler (d+1) a
    fun n => c n - shift (d+1) a n
      + shift (d+1) (fun i => k * conv S b i) n
      + shift (2*(d+1)+1) (fun i => (k*k) * b i) n

def product (k : R) (S : Seq R) (count n : Nat) : R :=
  initial k S n + correction k S count n

/-- The locally finite auxiliary product with its exact coefficient cutoff. -/
def auxiliary (k : R) (S : Seq R) (n : Nat) : R := product k S n n

end Products

private theorem shift_congr [OfNat R 0] (a b : Seq R) (d n : Nat)
    (e : ∀ i, i ≤ n → a i=b i) : shift d a n=shift d b n := by
  unfold shift
  split
  · exact e _ (by omega)
  · rfl

private theorem shift_below [OfNat R 0] (a b : Seq R) (d n : Nat) (hd : 0<d)
    (e : ∀ i, i < n → a i=b i) : shift d a n=shift d b n := by
  unfold shift
  split
  · exact e _ (by omega)
  · rfl

private theorem conv_congr [OfNat R 0] [Add R] [Mul R] (s S a b : Seq R) (n : Nat)
    (e : ∀ i, i ≤ n → s i=S i) (f : ∀ i, i ≤ n → a i=b i) :
    conv s a n=conv S b n := by
  unfold conv
  congr 1
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [e i (by omega), f (n-i) (by omega)]

/-- Strict triangularity holds at every finite cutoff in both coefficient rings. -/
theorem correction_below [OfNat R 0] [OfNat R 1] [Add R] [Sub R] [Mul R]
    (k : R) (S T : Seq R) (count n : Nat) (e : ∀ i, i<n → S i=T i) :
    correction k S count n = correction k T count n := by
  induction count generalizing n with
  | zero => rfl
  | succ d ih =>
    let a := product k S d
    let a' := product k T d
    let b := euler (d+1) a
    let b' := euler (d+1) a'
    have aa (i : Nat) (hi : i<n) : a i=a' i := by
      change initial k S i + correction k S d i = initial k T i + correction k T d i
      rw [initial, initial, e i hi, ih i (fun j hj => e j (by omega))]
    have bb (i : Nat) (hi : i<n) : b i=b' i := by
      change a i - shift (d+1) a i = a' i - shift (d+1) a' i
      rw [aa i hi, shift_congr a a' _ _ (fun j hj => aa j (by omega))]
    change correction k S d n - shift (d+1) a n +
      shift (d+1) (fun i => k*conv S b i) n + shift (2*(d+1)+1) (fun i => k*k*b i) n = _
    change _ = correction k T d n - shift (d+1) a' n +
      shift (d+1) (fun i => k*conv T b' i) n + shift (2*(d+1)+1) (fun i => k*k*b' i) n
    rw [ih n e, shift_below a a' _ n (by omega) aa,
      shift_below (fun i => k*conv S b i) (fun i => k*conv T b' i) _ n (by omega)
        (by intro i hi; rw [conv_congr S T b b' i (fun j hj => e j (by omega))
          (fun j hj => bb j (by omega))]),
      shift_below (fun i => k*k*b i) (fun i => k*k*b' i) _ n (by omega)
        (by intro i hi; rw [bb i hi])]

private theorem correction_stable [OfNat R 0] [OfNat R 1] [Add R] [Sub R] [Mul R]
    (subzero : ∀ a : R, a-0=a) (addzero : ∀ a : R, a+0=a)
    (S : Seq R) (k : R) (count n : Nat) (h : n≤count) :
    correction k S count n=correction k S n n := by
  induction count with
  | zero =>
    have e : n=0 := by omega
    subst n
    rfl
  | succ d ih =>
    by_cases e : n=d+1
    · subst n; rfl
    · simp only [correction, shift, if_neg (show ¬ d+1≤n by omega),
        if_neg (show ¬ 2*(d+1)+1≤n by omega), subzero, addzero]
      exact ih (by omega)

/-- Every longer cutoff gives the same degree-n auxiliary coefficient. -/
theorem product_stable_int (S : Seq Int) (k : Int) (count n : Nat) (h : n≤count) :
    product k S count n=auxiliary k S n := by
  unfold auxiliary product
  rw [correction_stable Int.sub_zero Int.add_zero S k count n h]

theorem product_stable_rat (S : Seq Rat) (k : Rat) (count n : Nat) (h : n≤count) :
    product k S count n=auxiliary k S n := by
  unfold auxiliary product
  rw [correction_stable (fun a : Rat => by grind) Rat.add_zero S k count n h]

/-- Multiplication at stage d+1 by the Euler factor and the paired quadratic factor. -/
theorem product_step (S : Seq Rat) (k : Rat) (d n : Nat) :
    let b := euler (d+1) (product k S d)
    product k S (d+1) n = b n + shift (d+1) (fun i => k*conv S b i) n
      + shift (2*(d+1)+1) (fun i => (k*k)*b i) n := by
  have assoc (a b c z w : Rat) : a+(b-c+z+w)=a+b-c+z+w := by grind
  exact assoc _ _ _ _ _

/-- Pairing the two original factors uses only U·V=q and S=U+V.
Taking t=qᵐ gives the factor at every nonnegative index m. -/
theorem source_pair {A : Type} [Lean.Grind.CommRing A] (k u v t q : A) (h : u*v=q) :
    (1+k*t*u)*(1+k*t*v) = 1+k*t*(u+v) + (k*k)*(t*t)*q := by
  rw [← h]
  grind

/-- The exceptional factor solves the source equation one degree at a time. -/
def symmetric (n : Nat) : Int :=
  2*unit n + (if n=1 then 1 else 0) +
    correction (-1) (fun i => if _h : i<n then symmetric i else 0) n n
termination_by n

private theorem symmetric_step (n : Nat) :
    symmetric n = 2*unit n + (if n=1 then 1 else 0) + correction (-1) symmetric n n := by
  rw [symmetric]
  congr 1
  apply correction_below
  intro i hi
  simp [hi]

theorem symmetric_equation (n : Nat) : auxiliary (-1) symmetric n = -unit n := by
  have h := symmetric_step n
  unfold auxiliary product initial
  split <;> rename_i e <;> simp [e] at h ⊢ <;> omega

theorem symmetric_zero : symmetric 0=2 := by
  simpa [unit,correction] using symmetric_step 0

def castSeq (S : Seq Int) : Seq Rat := fun i => (S i : Rat)

private theorem cast_sum (xs : List Int) :
    ((xs.sum : Int) : Rat) = (xs.map (fun v : Int => (v : Rat))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem cast_unit (n : Nat) : ((unit n : Int) : Rat) = unit n := by
  unfold unit
  split <;> simp

private theorem cast_initial (k : Int) (S : Seq Int) (n : Nat) :
    ((initial k S n : Int) : Rat) = initial (k : Rat) (castSeq S) n := by
  unfold initial
  split <;> simp [cast_unit, castSeq,Rat.add_zero]

private theorem cast_shift (a : Seq Int) (A : Seq Rat) (d n : Nat)
    (e : ∀ i, (a i : Rat) = A i) : ((shift d a n : Int) : Rat) = shift d A n := by
  unfold shift
  split <;> simp [e]

private theorem cast_conv (a b : Seq Int) (A B : Seq Rat) (n : Nat)
    (e : ∀ i, (a i : Rat) = A i) (f : ∀ i, (b i : Rat)=B i) :
    ((conv a b n : Int) : Rat)=conv A B n := by
  simp [conv,cast_sum,List.map_map,Function.comp_def,e,f]

private theorem cast_correction (k : Int) (S : Seq Int) (d n : Nat) :
    ((correction k S d n : Int) : Rat) = correction (k : Rat) (castSeq S) d n := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    let a := product k S d
    let A := product (k : Rat) (castSeq S) d
    let b := euler (d+1) a
    let B := euler (d+1) A
    have aa (i : Nat) : (a i : Rat)=A i := by
      simp [a, A, product, cast_initial, ih]
    have bb (i : Nat) : (b i : Rat)=B i := by
      simp [b, B, euler, aa, cast_shift a A _ _ aa]
    change ((correction k S d n - shift (d+1) a n +
      shift (d+1) (fun i => k*conv S b i) n +
      shift (2*(d+1)+1) (fun i => k*k*b i) n : Int) : Rat) = _
    change _ = correction (k : Rat) (castSeq S) d n - shift (d+1) A n +
      shift (d+1) (fun i => (k : Rat)*conv (castSeq S) B i) n +
      shift (2*(d+1)+1) (fun i => (k : Rat)*k*B i) n
    simp only [Rat.intCast_add, Rat.intCast_sub, ih]
    rw [cast_shift a A _ _ aa,
      cast_shift (fun i => k*conv S b i) (fun i => (k : Rat)*conv (castSeq S) B i) _ _
        (by intro i; simp [cast_conv S b (castSeq S) B i (fun _ => rfl) bb]),
      cast_shift (fun i => k*k*b i) (fun i => (k : Rat)*k*B i) _ _
        (by intro i; simp [bb])]

theorem auxiliary_cast (k : Int) (S : Seq Int) (n : Nat) :
    ((auxiliary k S n : Int) : Rat)=auxiliary (k : Rat) (castSeq S) n := by
  simp [auxiliary,product,cast_initial,cast_correction]

theorem rational_equation (n : Nat) : auxiliary (-1 : Rat) (castSeq symmetric) n = -unit n := by
  have h := congrArg (fun z : Int => (z : Rat)) (symmetric_equation n)
  simpa [auxiliary_cast,cast_unit] using h

/-- The unique rational solution of the unscaled paired source equation is integral. -/
theorem rational_unique (T : Seq Rat) (eqn : ∀ n, auxiliary (-1 : Rat) T n = -unit n) :
    T=castSeq symmetric := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have c := correction_below (-1 : Rat) T (castSeq symmetric) n n ih
    have t := eqn n
    have s := rational_equation n
    unfold auxiliary product initial at t s
    rw [c] at t
    grind

/-- Every coefficient at every integer k is integral for the unique rational source solution. -/
theorem auxiliary_integral (T : Seq Rat) (eqn : ∀ n, auxiliary (-1 : Rat) T n = -unit n)
    (k : Int) (n : Nat) : ∃ z : Int, auxiliary (k : Rat) T n = (z : Rat) := by
  rw [rational_unique T eqn]
  exact ⟨auxiliary k symmetric n, (auxiliary_cast k symmetric n).symm⟩

/-- A single rational series satisfies the source equation, and all its auxiliary products
have integer coefficients. -/
theorem unscaled_integrality :
    ∃ S : Seq Rat, (∀ n, auxiliary (-1 : Rat) S n = -unit n) ∧
      (∀ T : Seq Rat, (∀ n, auxiliary (-1 : Rat) T n = -unit n) → T=S) ∧
      (∀ k : Int, ∀ n, ∃ z : Int, auxiliary (k : Rat) S n=(z : Rat)) :=
  ⟨castSeq symmetric, rational_equation, rational_unique,
    auxiliary_integral _ rational_equation⟩

end GeneralizedParity.Unscaled
