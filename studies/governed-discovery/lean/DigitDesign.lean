import DigitKernel
import DigitAutomatonSeries

namespace GovernedDiscovery.DigitAutomaton
open PowerSeries

/-- The actual formal power series returned for each state by inverse design. -/
noncomputable def designedSeries {d : Nat} (hd : 1<d) {Q R : Type*} [CommSemiring R]
    (step : Q → Fin d → Q) (out : Q → R) (q : Q) : PowerSeries R :=
  PowerSeries.mk (eval hd step out q)

/-- A normalized generating-function system exists uniquely precisely when the
outputs are invariant under a zero transition. -/
theorem unique_series_iff {d : Nat} (hd : 1<d) {Q R : Type*} [CommSemiring R]
    (step : Q → Fin d → Q) (out : Q → R) :
    (∃! F : Q → PowerSeries R, (∀ q, coeff 0 (F q) = out q) ∧
        ∀ q, F q=∑ r : Fin d, X^r.val * dilate d (F (step q r))) ↔ Compatible hd step out := by
  constructor
  · rintro ⟨F,⟨norm,sys⟩,_⟩
    exact must_be_compatible hd (b:=fun q n => coeff n (F q))
      ⟨norm,(digit_series_iff (by omega) _ _).1 sys⟩
  · intro coh
    refine ⟨designedSeries hd step out,⟨?_,?_⟩,?_⟩
    · intro q; simp [designedSeries,eval_zero]
    · apply (digit_series_iff (by omega) step _).2
      intro q n r
      simp only [designedSeries,coeff_mk]
      exact eval_branch hd coh q n r
    · rintro G ⟨norm,sys⟩
      have h := eq_eval hd (b:=fun q n => coeff n (G q))
        ⟨norm,(digit_series_iff (by omega) step G).1 sys⟩
      funext q
      apply PowerSeries.ext
      intro n
      simpa [designedSeries] using congrFun (congrFun h q) n

/-- Failure of zero-padding makes even an infinite family of coefficient sequences
impossible. Here every zero digit flips a Boolean state with its own terminal label. -/
theorem incompatible_flip :
    ¬ ∃ b : Bool → Nat → Bool, Realizes (d:=2) (fun q _ => !q) id b := by
  intro ⟨b,h⟩
  have h0 := must_be_compatible (by decide : 1<2) h false
  contradiction

/-- Without a specified constant, the homogeneous equations have distinct solutions. -/
theorem unnormalized_not_unique :
    ∃ b c : Unit → Nat → Nat, Branches (d:=2) (fun q _ => q) b ∧
      Branches (d:=2) (fun q _ => q) c ∧ b≠c := by
  exact ⟨fun _ _ => 0,fun _ _ => 1,fun _ _ _=>rfl,fun _ _ _=>rfl,
    fun eq => by have h := congrFun (congrFun eq ()) 0; contradiction⟩

#print axioms unique_series_iff
#print axioms incompatible_flip
#print axioms unnormalized_not_unique
end GovernedDiscovery.DigitAutomaton
