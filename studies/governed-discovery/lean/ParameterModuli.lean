import OEISFamily

/-!
# Exact common moduli of the signed-square family

The positive moduli shared term by term by two members are precisely the
divisors of twice the difference between their parameters. The equivalence
also works for moduli zero and negative with Lean's integer remainder.
-/

namespace GeneralizedParity

private theorem sum_remainders {d : Int} (f g : Nat → Int) (l : List Nat)
    (h : ∀ i ∈ l, f i % d = g i % d) :
    (l.map f).sum % d = (l.map g).sum % d := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Int.add_emod, Int.add_emod (g i), h i (by simp),
        ih (fun j hj => h j (by simp [hj]))]

private theorem congr_square {d : Int} (a b : Nat → Int) (n : Nat)
    (h : ∀ i ≤ n, a i % d = b i % d) :
    squareCoeff a 0 n % d = squareCoeff b 0 n % d := by
  unfold squareCoeff
  simp only [Nat.zero_add]
  apply sum_remainders
  intro i hi
  rw [Int.mul_emod, Int.mul_emod (b i), h i (by have := List.mem_range.mp hi; omega), h (n-i) (by omega)]

private theorem param_two (t : Int) : familyCoeff t 2 = 2*t := by
  rw [family_step t 1]
  simp [squareCoeff, List.range_succ, family_step, family_zero]
  omega

theorem param_moduli_iff (s t d : Int) :
    (∀ n, familyCoeff s n % d = familyCoeff t n % d) ↔ d ∣ 2*(s-t) := by
  constructor
  · intro all
    have h := all 2
    rw [param_two, param_two, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← Int.dvd_iff_emod_eq_zero, ← Int.mul_sub] at h
    exact h
  · intro divides n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => rw [family_zero,family_zero]
      | succ j =>
        rw [family_step, family_step]
        have conv := congr_square (d:=d) (familyCoeff s) (familyCoeff t) j
          (fun i hi => ih i (by omega))
        by_cases even : j%2=0
        · simpa [even] using conv
        · simp only [if_neg even]
          let A := squareCoeff (familyCoeff s) 0 j
          let B := squareCoeff (familyCoeff t) 0 j
          have congrAB : A%d=B%d := conv
          have odd : j = 2*(j/2)+1 := by omega
          have bEven : B%2=0 :=
            (congrArg (fun i => squareCoeff (familyCoeff t) 0 i % 2) odd).trans
              (square_odd _ _ 0)
          have eq : B=2*(B/2) := by omega
          have factor : d ∣ s*B - t*B := by
            apply Int.dvd_trans divides
            refine ⟨B/2, ?_⟩
            grind
          change s*A % d=t*B % d
          calc
            s*A % d = s*B % d := by rw [Int.mul_emod, Int.mul_emod s B, congrAB]
            _ = t*B % d := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
                (Int.dvd_iff_emod_eq_zero.mp factor)

theorem a368634_a368635_mod6 (n : Nat) : a368634 n % 6 = a368635 n % 6 :=
  (param_moduli_iff 2 5 6).2 (by decide) n

theorem a368633_a368635_mod4 (n : Nat) : a368633 n % 4 = a368635 n % 4 :=
  (param_moduli_iff 3 5 4).2 (by decide) n

/-- At parameter one the family has the Catalan generating equation. -/
theorem catalan_family_iff (a : Nat → Int) :
    (a 0 = 1 ∧ ∀ n, a (n+1)=squareCoeff a 0 n) ↔ a=familyCoeff 1 := by
  rw [← signed_family_iff]
  unfold IsSignedFamily
  simp only [Int.sub_self, Int.zero_mul, Int.sub_zero]
  constructor <;> rintro ⟨h,eq⟩ <;> refine ⟨h, fun n => ?_⟩ <;>
    have := eq n <;> omega

theorem a368635_catalan_mod8 (n : Nat) : a368635 n % 8 = familyCoeff 1 n % 8 :=
  (param_moduli_iff 5 1 8).2 (by decide) n

#print axioms param_moduli_iff
#print axioms a368634_a368635_mod6
#print axioms catalan_family_iff
#print axioms a368635_catalan_mod8

end GeneralizedParity
