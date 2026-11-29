import EpochThreshold
import CounterLift
import Ruliology.CellularAutomata.Rule30RightPeriods

namespace Rule30Submission.EpochSingleton
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods Rule30Realization
open Rule30Submission.SourceMemory Rule30Submission.EpochBoundary Rule30Submission.EpochThreshold

def twoSeed (C : Nat) := evol (fun x : Int=>decide (x=0 ∨ x=C))

private theorem interior (C : Nat) : Same cell (twoSeed C) C C := by
  intro n hn x lo hi
  rw [←evol_seed]
  apply CounterLift.light
  intro z hl hr
  have off : z≠(C:Int) := by omega
  simp [seed,off]

private theorem collision (h : Nat) (phase : h%2=1) :
    Hot cell (twoSeed (2*h)) (2*h) (2*h) h ((h:Int)-1) := by
  have hp : 0<h := by omega
  have same := interior (2*h)
  have film : Film cell := fun _ _=>rfl
  have other : Film (twoSeed (2*h)) := fun _ _=>rfl
  have path (n : Nat) (hn : n≤h) : pass cell (2*h) h n=true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (pass cell (2*h) h n && gate cell (2*h) (h+n+1))=true
      rw [ih (by omega),Bool.true_and]
      unfold gate
      rw [cell_eq_false_of_gt _ _ (by omega)]; rfl
  have e:=east_product film other (2*h) (2*h) h h le_rfl (by omega) hp same
  rw [path h le_rfl,Bool.true_and,show h+h=2*h by omega] at e
  have init : E cell (twoSeed (2*h)) (2*h) (2*h)=true := by
    simp [E,twoSeed,evol,cell,show (2*h:Int)≠0 by omega]
  rw [init] at e
  have centerbit : cell (2*h-h) ((h:Int)-1)=true := by
    rw [show 2*h-h=h by omega]
    change R 1 h=true
    rw [R_one_eq,phase]; rfl
  have otherbit:=same h (by omega) ((h:Int)-1) (by omega) (by omega)
  rw [centerbit] at otherbit
  refine ⟨hp,by omega,by omega,by omega,?_⟩
  unfold productAt
  rw [centerbit,←otherbit,Bool.true_and,Bool.true_and,sub_add_cancel]
  exact (by decide : ∀ a b : Bool, xor a b=true → a≠b) _ _ e

/-- At every terminal C=2h with odd h, adding the cell (0,C) to the
    original singleton changes exactly one interior bond. Every co-terminal
    masked response of width at most C flips precisely at widths C-1 and C. -/
theorem singleton_threshold (h : Nat) (phase : h%2=1) :
    Hot cell (twoSeed (2*h)) (2*h) (2*h) h ((h:Int)-1) ∧
    (∀ r x, Hot cell (twoSeed (2*h)) (2*h) (2*h) r x → r=h ∧ x=(h:Int)-1) ∧
    ∀ q≤2*h, xor (score cell (2*h) q) (score (twoSeed (2*h)) (2*h) q)=decide (2*h≤q+1) := by
  have hot:=collision h phase
  have same:=interior (2*h)
  have film : Film cell := fun _ _=>rfl
  have other : Film (twoSeed (2*h)) := fun _ _=>rfl
  exact ⟨hot,fun _ _ hit=>unique_source film other le_rfl same hit hot,
    read_hot film other le_rfl same hot⟩


/-- The genuine quadratic discrepancy at the collision and the extra initial
    eastern cell conceal one another from the fixed center through age 2h,
    including the terminal tick where information from (0,2h) first can arrive. -/
theorem concealed (h : Nat) (phase : h%2=1) :
    ∀ t≤2*h, cell t 0=twoSeed (2*h) t 0 := by
  have hp : 0<h := by omega
  let C:=2*h
  let v:=twoSeed C
  have film : Film cell := fun _ _=>rfl
  have other : Film v := fun _ _=>rfl
  have same : Same cell v C C:=interior C
  intro t ht
  by_cases early : t<C
  · have e:=same (C-t) (by omega) 0 (by omega) (by omega)
    rw [show C-(C-t)=t by omega] at e
    exact e
  · have eqn : t=C := by dsimp [C] at *; omega
    subst t
    have pos : 0<C := by dsimp [C]; omega
    have w:=west_const film other C C (C-1) le_rfl (by omega) same
    rw [show C-1+1=C by omega] at w
    have w0 : W cell v C C=false := by
      have a : -(C:Int)≠0 := by omega
      have b : -(C:Int)≠(C:Int) := by omega
      simp [W,v,twoSeed,evol,cell,a,b]
    rw [w0] at w
    have closed : gate cell C h=false := by
      unfold gate; rw [show C-h=h by dsimp [C]; omega]
      change (!(R 1 h))=false
      rw [R_one_eq,phase]; rfl
    have stop : (gate cell C 1 && E cell v C 1)=false := by
      by_cases one : h=1
      · rw [one] at closed
        rw [closed,Bool.false_and]
      · have b:= (step film other C C (h-1) le_rfl (by dsimp [C]; omega) (by omega) same).2
        rw [show h-1+1=h by omega,closed,Bool.false_and] at b
        have reach := east_product film other C C 1 (h-2) le_rfl (by dsimp [C]; omega) (by decide) same
        rw [show 1+(h-2)=h-1 by omega,b,Bool.and_false] at reach
        rw [reach,Bool.and_false]
    have a:=film (C-1) 0
    have b:=other (C-1) 0
    have interior₁:=same 1 (by omega) 0 (by decide) (by decide)
    rw [show C-1+1=C by omega] at a b
    simp only [rule,zero_sub,zero_add] at a b
    simp only [W,Nat.cast_one] at w
    simp only [gate,E,Nat.cast_one,sub_self] at stop
    change cell C 0=v C 0
    rw [a,b,←interior₁]
    exact (by decide : ∀ a b c d e : Bool, false=xor a b → (!c && xor d e)=false →
      xor a (c || d)=xor b (c || e)) _ _ _ _ _ w stop

end Rule30Submission.EpochSingleton
