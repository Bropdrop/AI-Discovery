import ModEightCoefficients
import ParameterModuli
import Mathlib.Tactic.Ring

/-!
# Exact common modulus of every signed-square odd tail

The lower bound uses a doubled-modulus lift for a self-convolution.
The upper bound uses a four-coefficient integer Bézout certificate.
The family and the odd mod-eight congruence are imported from the frozen
GeneralizedParity package.
-/

set_option linter.unnecessarySeqFocus false

namespace GovernedDiscovery.Hanna
open GeneralizedParity

/-- Every odd coefficient from index five on agrees modulo d. -/
def TailAgrees (s t d : Int) : Prop :=
  ∀ m : Nat, d ∣ familyCoeff s (2*(m+2)+1) - familyCoeff t (2*(m+2)+1)

private theorem peel (a : Nat → Int) (s n : Nat) :
    squareCoeff a s (n + 2) =
      2 * (a s * a (s + (n + 2))) + squareCoeff a (s + 1) n := by
  unfold squareCoeff
  rw [List.range_succ, List.map_append, List.sum_append_int, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons,
    List.map_nil, List.sum_nil, Int.add_zero, Nat.add_zero, Nat.sub_zero, Nat.sub_self]
  have middle : ((List.range (n + 1)).map (fun i =>
      a (s + (i + 1)) * a (s + (n + 2 - (i + 1))))).sum =
      ((List.range (n + 1)).map (fun i =>
      a (s + 1 + i) * a (s + 1 + (n - i)))).sum := by
    congr 1
    apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    congr 2 <;> omega
  rw [middle, Int.mul_comm (a (s + (n+2))) (a s)]
  omega

private theorem central (w a b : Int) (h : 2*w ∣ a-b) : 4*w ∣ a*a-b*b := by
  obtain ⟨i, hi⟩ := h
  have eq : a=b+2*w*i := by omega
  refine ⟨i*(b+w*i),?_⟩
  rw [eq]; ring

private theorem pair (w a b c d : Int) (h₁ : 2*w ∣ a-b) (h₂ : 2*w ∣ c-d) :
    4*w ∣ 2*(a*c)-2*(b*d) := by
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  have ea : a=b+2*w*i := by omega
  have ec : c=d+2*w*j := by omega
  refine ⟨i*d+b*j+2*w*i*j,?_⟩
  rw [ea,ec]; ring

/-- Coefficientwise congruence modulo 2w for two series upgrades to
congruence modulo 4w for their squares, including negative and zero w. -/
theorem doubled_square (w : Int) (a b : Nat → Int)
    (h : ∀ i, 2*w ∣ a i-b i) (start n : Nat) :
    4*w ∣ squareCoeff a start n - squareCoeff b start n := by
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
    cases n with
    | zero => simpa [squareCoeff,List.range_succ] using central w _ _ (h start)
    | succ n =>
      cases n with
      | zero =>
        have h' := pair w _ _ _ _ (h start) (h (start+1))
        simp only [squareCoeff,List.range_succ,List.map_append,List.sum_append_int]
        simpa [List.map_cons,List.sum_cons,List.sum_nil,Int.mul_comm (a (start+1)),
          Int.mul_comm (b (start+1)),two_mul] using h'
      | succ m =>
        rw [peel,peel]
        have p := pair w _ _ _ _ (h start) (h (start+(m+2)))
        obtain ⟨i,hi⟩ := p
        obtain ⟨j,hj⟩ := ih m (by omega) (start+1)
        refine ⟨i+j,?_⟩
        rw [Int.mul_add]
        omega

theorem odd_difference_lift (s t : Int) (m : Nat) :
    4*(s-t) ∣ familyCoeff s (2*m+1)-familyCoeff t (2*m+1) := by
  have all := (param_moduli_iff s t (2*(s-t))).mpr (Int.dvd_refl _)
  have h (i : Nat) : 2*(s-t) ∣ familyCoeff s i-familyCoeff t i :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (all i))
  simp only [family_step s (2*m),family_step t (2*m),if_pos (show 2*m%2=0 by omega),Int.one_mul]
  exact doubled_square (s-t) _ _ h 0 (2*m)

private theorem odd_join (a x : Int) (ha : a%2=1) (h₁ : 4*a ∣ x) (h₂ : 8 ∣ x) :
    8*a ∣ x := by
  obtain ⟨b,hb⟩ := h₁
  obtain ⟨c,hc⟩ := h₂
  rw [Int.mul_assoc] at hb
  have ee : a*b=2*c := by omega
  have bmod := congrArg (fun z : Int => z%2) ee
  change (a*b)%2=(2*c)%2 at bmod
  rw [Int.mul_emod,ha,Int.one_mul] at bmod
  have b2 : b = 2*(b/2) := by omega
  refine ⟨b/2,?_⟩
  rw [hb]
  conv => lhs; rw [b2]
  ring

private theorem uniform_lower (s t : Int) :
    TailAgrees s t ((if (s-t)%2=0 then 4 else 8)*(s-t)) := by
  intro m
  split
  · exact odd_difference_lift s t _
  · rename_i hh
    have h8 := (GeneralizedParity.ModEightCoeff.odd_family_mod_eight s m).trans
      (GeneralizedParity.ModEightCoeff.odd_family_mod_eight t m).symm
    exact odd_join _ _ (by omega) (odd_difference_lift s t _)
      (Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h8))

private def tab (t : Int) : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 2*t
  | 3 => 4*t+1
  | 4 => 12*t^2+2*t
  | 5 => 28*t^2+12*t+2
  | 6 => 96*t^3+32*t^2+4*t
  | 7 => 240*t^3+144*t^2+40*t+5
  | 8 => 880*t^4+440*t^3+100*t^2+10*t
  | 9 => 2288*t^4+1760*t^3+660*t^2+140*t+14
  | 10 => 8736*t^5+5824*t^4+1872*t^3+336*t^2+28*t
  | 11 => 23296*t^5+21840*t^4+10192*t^3+2912*t^2+504*t+42
  | _ => 0

private theorem tab_step (t : Int) (i : Nat) (hi : i < 11) :
    tab t (i+1)=(if i%2=0 then 1 else t)*squareCoeff (tab t) 0 i := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst i <;>
    norm_num [squareCoeff,List.range_succ,List.sum_append_int,tab] <;> ring

private theorem tab_eq (t : Int) (n : Nat) (hn : n ≤ 11) : familyCoeff t n=tab t n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact family_zero t
    | succ n =>
      rw [family_step,tab_step t n (by omega)]
      congr 1
      unfold squareCoeff; congr 1; apply List.map_congr_left
      intro i hi
      have := List.mem_range.mp hi
      simp only [Nat.zero_add]
      rw [ih i (by omega) (by omega),ih (n-i) (by omega) (by omega)]

private def f₂ (S : Int) := 7*S+3
private def f₃ (S P : Int) := -60*P+60*S^2+36*S+10
private def f₄ (S P : Int) := -1144*P*S-440*P+572*S^3+440*S^2+165*S+35
private def f₅ (S P : Int) :=
  5824*P^2-17472*P*S^2-10920*P*S-2548*P+5824*S^4+5460*S^3+2548*S^2+728*S+126

private theorem finite_differences (s t d : Int) (h : TailAgrees s t d) :
    let k := 4*(s-t)
    let S := s+t
    let P := s*t
    d ∣ k*f₂ S ∧ d ∣ k*f₃ S P ∧ d ∣ k*f₄ S P ∧ d ∣ k*f₅ S P := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · have hx := h 0
    change d ∣ familyCoeff s 5 - familyCoeff t 5 at hx
    rw [tab_eq s 5 (by decide),tab_eq t 5 (by decide)] at hx
    simp only [tab] at hx
    convert hx using 1 <;> unfold f₂ <;> ring_nf
  · have hx := h 1
    change d ∣ familyCoeff s 7 - familyCoeff t 7 at hx
    rw [tab_eq s 7 (by decide),tab_eq t 7 (by decide)] at hx
    simp only [tab] at hx
    convert hx using 1 <;> unfold f₃ <;> ring_nf
  · have hx := h 2
    change d ∣ familyCoeff s 9 - familyCoeff t 9 at hx
    rw [tab_eq s 9 (by decide),tab_eq t 9 (by decide)] at hx
    simp only [tab] at hx
    convert hx using 1 <;> unfold f₄ <;> ring_nf
  · have hx := h 3
    change d ∣ familyCoeff s 11 - familyCoeff t 11 at hx
    rw [tab_eq s 11 (by decide),tab_eq t 11 (by decide)] at hx
    simp only [tab] at hx
    convert hx using 1 <;> unfold f₅ <;> ring_nf

private theorem comb {d a b : Int} (ha : d ∣ a) (hb : d ∣ b) (u v : Int) :
    d ∣ u*a+v*b := Int.dvd_add (Int.dvd_mul_of_dvd_right ha) (Int.dvd_mul_of_dvd_right hb)

private theorem twice_fixed_divisor (d k S P : Int) (h₂ : d ∣ k*f₂ S)
    (h₃ : d ∣ k*f₃ S P) (h₄ : d ∣ k*f₄ S P) (h₅ : d ∣ k*f₅ S P) : d ∣ 2*k := by
  have g₃ : d ∣ 2*k*(137-1470*P) := by
    convert comb h₃ h₂ 49 (-(420*S+72)) using 1 <;> unfold f₂ f₃ <;> ring
  have g₄ : d ∣ 2*k*(8624*P+13) := by
    convert comb h₄ h₂ 343 (-(-56056*P+28028*S^2+9548*S+3993)) using 1 <;>
      unfold f₂ f₄ <;> ring
  have g₅ : d ∣ 2*k*(998816*P^2-184730*P+8349) := by
    convert comb h₅ h₂ 343 (-(-168168*P+285376*S^3+145236*S^2+S*(62608-856128*P)+8840))
      using 1 <;> unfold f₂ f₅ <;> ring
  have hA : d ∣ 2*k*1200598 := by
    convert comb g₃ g₄ 8624 1470 using 1 <;> ring
  have hB : d ∣ 2*k*(-414643096) := by
    convert comb g₅ g₃ (1470^2) (1468259520*P-134715308) using 1 <;> ring
  have h196 : d ∣ 196*k := by
    convert comb hA hB (-1839753) (-5327) using 1 <;> ring
  have h36 : d ∣ 36*k := by
    convert comb h196 h₂ (S^2) (-(4*(7*S-3))) using 1 <;> unfold f₂ <;> ring
  have h4 : d ∣ 4*k := by
    convert comb h196 h36 (-2) 11 using 1 <;> ring
  convert comb h₃ h4 1 (-(-15*P+15*S^2+9*S+2)) using 1 <;> unfold f₃ <;> ring

/-- The common modulus of all odd coefficients from index five is sharp
for every parameter pair. At equal parameters every modulus is allowed.
For distinct parameters take the absolute value on the right for the
greatest positive modulus. -/
theorem hanna_odd_tail_sharp (s t d : Int) :
    TailAgrees s t d ↔ d ∣ (if (s-t)%2=0 then 4 else 8)*(s-t) := by
  constructor
  · intro h
    obtain ⟨h₂,h₃,h₄,h₅⟩ := finite_differences s t d h
    have h2k := twice_fixed_divisor d (4*(s-t)) (s+t) (s*t) h₂ h₃ h₄ h₅
    split
    · rename_i ev
      have es : f₂ (s+t)%2=1 := by unfold f₂; omega
      have eq : f₂ (s+t)=2*(f₂ (s+t)/2)+1 := by omega
      have hlin := comb h₂ h2k 1 (-(f₂ (s+t)/2))
      have ident (k n : Int) (hn : n=2*(n/2)+1) : 1*(k*n)+(-(n/2))*(2*k)=k := by
        calc _ = k*(n-2*(n/2)) := by ring
             _ = k*1 := by rw [show n-2*(n/2)=1 by omega]
             _ = _ := Int.mul_one _
      rwa [ident _ _ eq] at hlin
    · convert h2k using 1 <;> ring
  · intro h m
    exact Int.dvd_trans h (uniform_lower s t m)

#print axioms doubled_square
#print axioms odd_difference_lift
#print axioms hanna_odd_tail_sharp
end GovernedDiscovery.Hanna
