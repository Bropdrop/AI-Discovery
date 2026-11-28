import ModEightCoefficients
import ParameterModuli

namespace GeneralizedParity.ModEightCoeff

private def delta (s t : Int) (m : Nat) :=
  familyCoeff s (2*(m+2)+1)-familyCoeff t (2*(m+2)+1)

/-- Equality modulo d at every odd index n ≥ 5. -/
def OddTailCongruent (s t d : Int) : Prop :=
  ∀ m : Nat, familyCoeff s (2*(m+2)+1)%d=familyCoeff t (2*(m+2)+1)%d

private theorem tail_dvd {s t d : Int} : OddTailCongruent s t d ↔ ∀ m, d ∣ delta s t m := by
  unfold OddTailCongruent delta
  simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.dvd_iff_emod_eq_zero]

private theorem eight_dvd (s t : Int) (m : Nat) : 8 ∣ delta s t m :=
  tail_dvd.mp (fun i=>(odd_family_mod_eight s i).trans (odd_family_mod_eight t i).symm) m

private theorem combination {d a b : Int} (ha : d ∣ a) (hb : d ∣ b) (u v : Int) :
    d ∣ u*a+v*b := Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)

private theorem join {x : Int} (h₁ : 8 ∣ x) (h₂ : 3 ∣ x) : 24 ∣ x := by
  simp only [Int.dvd_iff_emod_eq_zero] at *
  omega

private theorem table_eq (t : Int) (T : Nat → Int) (k : Nat) (start : T 0=1)
    (step : ∀ i:Fin k, T (i.val+1) =
      (if i.val%2=0 then 1 else t) * squareCoeff T 0 i.val) :
    ∀ i≤k, familyCoeff t i=T i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => intro _; exact (family_zero t).trans start.symm
    | succ n =>
      intro hn
      rw [family_step,step ⟨n,by omega⟩]
      congr 1
      unfold squareCoeff
      congr 1
      apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      simp only [Nat.zero_add]
      rw [ih j (by omega) (by omega),ih (n-j) (by omega) (by omega)]

private theorem at9 : delta 3 2 2=185600 := by
  let F : Nat → Int := fun n => [1,1,6,13,114,290,2892,7901,84090,239222].getD n 0
  let G : Nat → Int := fun n => [1,1,4,9,52,138,904,2581,18020,53622].getD n 0
  have hf := table_eq 3 F 9 (by decide) (by decide) 9 (by decide)
  have hg := table_eq 2 G 9 (by decide) (by decide) 9 (by decide)
  change familyCoeff 3 9-familyCoeff 2 9=185600
  rw [hf,hg]; decide

/-- Exact integer moduli for the odd tail of A368633 versus A368634. -/
theorem odd_tail_633_634 (d : Int) : OddTailCongruent 3 2 d ↔ d ∣ 8 := by
  rw [tail_dvd]
  constructor
  · intro h
    have d0 : delta 3 2 0=152 := by decide +kernel
    have d2 := at9
    have hh := combination (h 0) (h 2) (-1221) 1
    rw [d0,d2] at hh
    exact hh
  · intro h m; exact Int.dvd_trans h (eight_dvd 3 2 m)

/-- Exact integer moduli for the odd tail of A368633 versus A368635. -/
theorem odd_tail_633_635 (d : Int) : OddTailCongruent 3 5 d ↔ d ∣ 8 := by
  rw [tail_dvd]
  constructor
  · intro h
    have d0 : delta 3 5 0= -472 := by decide +kernel
    have d1 : delta 3 5 1= -25904 := by decide +kernel
    have hh := combination (h 0) (h 1) (-933) 17
    rw [d0,d1] at hh
    exact hh
  · intro h m; exact Int.dvd_trans h (eight_dvd 3 5 m)

/-- Exact integer moduli for the odd tail of A368634 versus A368635. -/
theorem odd_tail_634_635 (d : Int) : OddTailCongruent 2 5 d ↔ d ∣ 24 := by
  rw [tail_dvd]
  constructor
  · intro h
    have d0 : delta 2 5 0= -624 := by decide +kernel
    have d1 : delta 2 5 1= -31224 := by decide +kernel
    have hh := combination (h 0) (h 1) 50 (-1)
    rw [d0,d1] at hh
    exact hh
  · intro h m
    have h3 := (param_moduli_iff 2 5 3).mpr (by decide)
    exact Int.dvd_trans h (join (eight_dvd 2 5 m)
      (tail_dvd.mp (fun i=>h3 (2*(i+2)+1)) m))

#print axioms odd_tail_633_634
#print axioms odd_tail_633_635
#print axioms odd_tail_634_635
end GeneralizedParity.ModEightCoeff
