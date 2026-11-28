import FactorProductsHigher
import ParameterModuli

/-! The Catalan coefficients are the canonical signed family at parameter one,
as characterized by `catalan_family_iff`. Transfer a recurrence modulo any
integer modulus to those coefficients, then apply it to the theta products. -/

namespace GeneralizedParity.Products

theorem congr_catalan_of_square (a : Series) (m : Int)
    (h0 : a 0 % m = 1 % m)
    (hs : ∀ n, a (n+1) % m = conv a a n % m) (n : Nat) :
    a n % m = familyCoeff 1 n % m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [family_zero] using h0
    | succ n =>
      have cat := ((catalan_family_iff (familyCoeff 1)).2 rfl).2 n
      have e : familyCoeff 1 (n+1) = conv (familyCoeff 1) (familyCoeff 1) n := by
        simpa [squareCoeff, conv] using cat
      rw [hs, e]
      exact conv_congr_mod a a (familyCoeff 1) (familyCoeff 1) n m
        (fun i hi => ih i (by omega)) (fun i hi => ih i (by omega))

/-- A268301(n) is the n-th ordinary Catalan number modulo eight. -/
theorem thetaG_catalan_mod_eight (n : Nat) : thetaG n % 8 = familyCoeff 1 n % 8 :=
  congr_catalan_of_square thetaG 8 (by rw [theta_zero.2]) theta_square_mod_eight n

/-- The positive-index A268300 terms are the negatives of the shifted Catalan numbers modulo eight. -/
theorem thetaF_catalan_mod_eight (n : Nat) : thetaF (n+1) % 8 = (-familyCoeff 1 n) % 8 := by
  have h := theta_shift_mod_eight n
  have c := thetaG_catalan_mod_eight n
  omega

end GeneralizedParity.Products
