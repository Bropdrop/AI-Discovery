import DigitDesign
import Mathlib.Data.ZMod.Basic

namespace GovernedDiscovery.DigitAutomaton
open PowerSeries

/-- An integral source with the prescribed digit transitions may include an
independent, arbitrary error series at each state, multiplied by m. -/
def HasIntegralCorrection {Q : Type*} {d : Nat} (m : Nat) (step : Q → Fin d → Q)
    (A : Q → PowerSeries Int) : Prop :=
  ∃ E : Q → PowerSeries Int, ∀ q,
    A q=(∑ r : Fin d, X^r.val * dilate d (A (step q r))) + m • E q

theorem correction_iff_branches {Q : Type*} {d : Nat} (hd : 0<d) (m : Nat)
    (step : Q → Fin d → Q) (A : Q → PowerSeries Int) :
    HasIntegralCorrection m step A ↔
      Branches step (fun q n => ((coeff n (A q) : Int) : ZMod m)) := by
  let rhs (q : Q) : PowerSeries Int := ∑ r : Fin d, X^r.val * dilate d (A (step q r))
  have sec (q : Q) (n : Nat) (r : Fin d) :
      coeff (d*n+r.val) (rhs q) = coeff n (A (step q r)) := coeff_section_sum hd step A q n r
  constructor
  · rintro ⟨E,h⟩ q n r
    have eqn := congrArg (coeff (d*n+r.val)) (h q)
    rw [map_add,map_nsmul,nsmul_eq_mul,coeff_section_sum hd step A] at eqn
    simp [eqn,CharP.cast_eq_zero]
  · intro branches
    let E (q : Q) := PowerSeries.mk (fun n => (coeff n (A q)-coeff n (rhs q))/(m:Int))
    refine ⟨E,fun q => PowerSeries.ext fun n => ?_⟩
    rw [map_add,map_nsmul,nsmul_eq_mul]
    simp only [E,coeff_mk]
    change coeff n (A q)=coeff n (rhs q)+(m:Int)*((coeff n (A q)-coeff n (rhs q))/(m:Int))
    let r : Fin d := ⟨n%d,Nat.mod_lt _ hd⟩
    have split : d*(n/d)+r.val=n := Nat.div_add_mod _ _
    have b := branches q (n/d) r
    have s := sec q (n/d) r
    rw [split] at b s
    dsimp only at b
    have dvd : (m:Int) ∣ coeff n (A q)-coeff n (rhs q) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1
      rw [Int.cast_sub,s,b,sub_self]
    rw [Int.mul_comm,Int.ediv_mul_cancel dvd]
    omega

/-- Complete inverse criterion, for arbitrary moduli and target outputs. The
corrections exist if and only if every integer coefficient has its target residue. -/
theorem integral_inverse_iff {Q : Type*} {d : Nat} (hd : 1<d) (m : Nat)
    (step : Q → Fin d → Q) (out : Q → ZMod m) (coherent : Compatible hd step out)
    (A : Q → PowerSeries Int) :
    ((∀ q, ((coeff 0 (A q) : Int) : ZMod m)=out q) ∧ HasIntegralCorrection m step A) ↔
      ∀ q n, ((coeff n (A q) : Int) : ZMod m)=eval hd step out q n := by
  rw [correction_iff_branches (by omega)]
  let b (q : Q) (n : Nat) := ((coeff n (A q) : Int) : ZMod m)
  change Realizes step out b ↔ ∀ q n, b q n=eval hd step out q n
  rw [is_solution_iff hd step out]
  exact ⟨fun h q n => congrFun (congrFun h.2 q) n,
    fun h => ⟨coherent,funext fun q => funext (h q)⟩⟩

#print axioms correction_iff_branches
#print axioms integral_inverse_iff
end GovernedDiscovery.DigitAutomaton
