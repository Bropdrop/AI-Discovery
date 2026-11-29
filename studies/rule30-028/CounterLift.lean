import CounterCone

namespace Rule30Submission.CounterLift
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Submission.Collision

theorem light (v u : Row) (n : Nat) (x : Int)
    (h : ∀ z, x-n≤z → z≤x+n → v z=u z) : evol v n x=evol u n x := by
  induction n generalizing x with
  | zero => exact h x (by omega) (by omega)
  | succ n ih =>
    simp only [evol,ih (x-1) (fun z a b => h z (by omega) (by omega)),
      ih x (fun z a b => h z (by omega) (by omega)),ih (x+1) (fun z a b => h z (by omega) (by omega))]

theorem shift (v : Row) (A s : Nat) (x : Int) : evol v (A+s) x=evol (evol v A) s x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    change rule (evol v (A+s) (x-1)) (evol v (A+s) x) (evol v (A+s) (x+1))=_
    rw [ih,ih,ih]; rfl

-- Starting with two white rightmost cells, solve each preceding bit by left-permutivity.
private def back (g : Row) (R : Int) : Nat → Bool
  | 0 | 1 => false
  | n+2 => xor (g (R-(n:Int))) (back g R (n+1) || back g R n)

private def before (g : Row) (R : Int) (x : Int) := back g R (R+1-x).toNat

private theorem one_step (g : Row) (R x : Int) (hi : x≤R) : evol (before g R) 1 x=g x := by
  let n := (R-x).toNat
  change rule (back g R _) (back g R _) (back g R _)=g x
  rw [show (R+1-(x-1)).toNat=n+2 by dsimp [n]; omega,
    show (R+1-x).toNat=n+1 by dsimp [n]; omega,show (R+1-(x+1)).toNat=n by dsimp [n]; omega,
    back,show R-(n:Int)=x by dsimp [n]; omega]
  exact xor_xor_cancel _ _

def Bounded (v : Row) := ∃ R : Nat, ∀ z : Int, z < -(R:Int) ∨ (R:Int)<z → v z=false

-- Any requested finite row segment at any age has a bounded-support antecedent.
theorem patch (g : Row) (A : Nat) (R : Nat) :
    ∃ v : Row, Bounded v ∧ ∀ x : Int, -(R:Int)≤x → x≤R → evol v A x=g x := by
  induction A generalizing g R with
  | zero =>
    let v : Row := fun x => if -(R:Int)≤x ∧ x≤R then g x else false
    refine ⟨v,⟨R,fun z h => ite_eq_right (by omega)⟩,?_⟩
    intro x l h
    exact ite_eq_left ⟨l,h⟩
  | succ A ih =>
    obtain ⟨v,b,h⟩ := ih (before g R) (R+1)
    refine ⟨v,b,?_⟩
    intro x l r
    change rule _ _ _=_
    rw [h (x-1) (by omega) (by omega),h x (by omega) (by omega),h (x+1) (by omega) (by omega)]
    exact one_step g R x r

-- A difference at the leftmost point of a light cone reaches the tip unchanged.
theorem tip_flip (u v : Row) (s : Nat) (x : Int)
    (same : ∀ z, x-s<z → z≤x+s → u z=v z) (diff : u (x-s)≠v (x-s)) :
    evol u s x≠evol v s x := by
  induction s generalizing x with
  | zero => simpa [evol] using diff
  | succ s ih =>
    have left := ih (x-1) (fun z l r => same z (by omega) (by omega))
      (by simpa only [show x-1-(s:Int)=x-((s+1:Nat):Int) by omega] using diff)
    have mid := light u v s x (fun z l r => same z (by omega) (by omega))
    have right := light u v s (x+1) (fun z l r => same z (by omega) (by omega))
    simp only [evol,rule,mid,right]
    exact fun e => left (Bool.xor_left_inj.mp e)

end Rule30Submission.CounterLift
