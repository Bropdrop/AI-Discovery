import ReflectedCatalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

namespace GovernedDiscovery.ReflectedSquareZero
open PowerSeries GovernedDiscovery.ReflectedSource
variable {R : Type*} [CommRing R]

theorem odd_identity {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b) :
    oddPart A = X*((evenPart A)^2+(oddPart A)^2) := by
  have he := even_identity hA
  unfold Relation at hA
  linear_combination hA - he + sum_parts A

private theorem vanish {D H : PowerSeries R} (h : D = X*H*D) : D = 0 := by
  have hn (n : ℕ) : X^n ∣ D := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨d,hd⟩ := ih
      use H*d
      calc D = X*H*D := h
           _ = X^(n+1)*(H*d) := by rw [hd,pow_succ]; ring
  ext n
  simpa using X_pow_dvd_iff.mp (hn (n+1)) n (Nat.lt_succ_self n)

/-- The first-order change of both reflected components at a square-zero scalar. -/
theorem square_zero_components {ε E O T K : PowerSeries R} (hn : ε^2 = 0)
    (he : E = 1+X*ε*E*O) (ho : O = X*(E^2+O^2))
    (ht : T = X*(1+T^2)) (hk : (1-2*X*T)*K=1) :
    E=1+ε*X*T ∧ O=T+ε*X*(K-1) := by
  have he₁ : ε*E=ε := by linear_combination ε*he + (X*E*O)*hn
  have he₂ : ε*E^2=ε := by linear_combination (E+1)*he₁
  have hm : ε*(O-T)=0 := by
    apply vanish (H := O+T)
    linear_combination ε*ho - ε*ht + X*he₂
  have hE : E=1+ε*X*T := by
    linear_combination he + (X*O)*he₁ + X*hm
  have hp : T+ε*X*(K-1)=X*(E^2+(T+ε*X*(K-1))^2) := by
    rw [hE]
    linear_combination ht + ε*X*hk - (X^3*(T^2+(K-1)^2))*hn
  refine ⟨hE,sub_eq_zero.mp ?_⟩
  apply vanish (H := O+(T+ε*X*(K-1)))
  linear_combination ho-hp

theorem reflected_first_order {A : PowerSeries ℤ} {b : ℤ} (hA : Relation A b)
    (f : ℤ →+* R) (h : (f b)^2=0) (T K : PowerSeries R)
    (ht : T=X*(1+T^2)) (hk : (1-2*X*T)*K=1) :
    map f A=1+T+C (f b)*(X*T+X*(K-1)) := by
  have hn : (C (f b) : PowerSeries R)^2=0 := by rw [← map_pow,h,map_zero]
  have he := congrArg (map f) (even_identity hA)
  have ho := congrArg (map f) (odd_identity hA)
  have hs := congrArg (map f) (sum_parts A)
  simp only [map_add,map_one,map_mul,map_X,map_C,map_pow] at he ho hs
  obtain ⟨he',ho'⟩ := square_zero_components hn he ho ht hk
  rw [← hs,he',ho']
  ring

end GovernedDiscovery.ReflectedSquareZero
