import R033
import Ruliology.CellularAutomata.Rule30Ether
import Mathlib.Tactic

namespace Rule30Submission.TimingEther
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Ether

/-- Shift the period-seven ether so its alternating temporal column sits at 0. -/
def field (t : Nat) (x : Int) := ether ((x+3)%7).toNat (t%4)

private theorem tick (t : Nat) (x : Int) : field (t+1) x =
    rule (field t (x-1)) (field t x) (field t (x+1)) := by
  let j:=((x+3)%7).toNat
  have base:=ether_rule j (t%4)
  have l : ((x-1+3)%7).toNat%7=(j+6)%7 := by dsimp [j];omega
  have r : ((x+1+3)%7).toNat%7=(j+1)%7 := by dsimp [j];omega
  unfold field
  rw [ether_congr (φ':=t%4+1) rfl (by omega),base,
    ether_congr (j:=((x-1+3)%7).toNat) (j':=j+6) l rfl,
    ether_congr (j:=((x+1+3)%7).toNat) (j':=j+1) r rfl]

theorem orbit (t : Nat) (x : Int) : evol (field 0) t x=field t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [evol,ih,ih,ih,tick]

private theorem clock (t : Nat) : field t 0 = decide (t%2=1) := by
  have tab : ∀u : Fin 4,field u.val 0=decide (u.val%2=1) := by decide +kernel
  simpa only [field,Nat.mod_mod,show t%4%2=t%2 by omega] using tab ⟨t%4,by omega⟩

private def west (p : Nat) (a s d : Nat) := field (a+s) (- (d:Int))≠field (a+p+s) (- (d:Int))
private def east (p : Nat) (a s d : Nat) := field (a+s) d≠field (a+p+s) d
private def diff (p : Nat) (a s : Nat) :=
    (field (a+s) 0 || field (a+s) 1)≠(field (a+p+s) 0 || field (a+p+s) 1)

/-- On a single genuine whole-line evolution with an alternating center,
the same period class realizes both an immediate and a gate-delayed arrival
arbitrarily late. The first differing eastern depth is one in both phases. -/
theorem two_phases (p a : Nat) (phase : p%4=2) :
    (∀s,field (a+s) 0=field (a+p+s) 0) ∧
    (a%4=0 → east p a 0 1 ∧ west p a 0 1 ∧ diff p a 0) ∧
    (a%4=1 → east p a 0 1 ∧ ¬west p a 0 1 ∧ west p a 0 2 ∧ ¬diff p a 0 ∧ diff p a 1) := by
  refine ⟨fun s=>by rw [clock,clock,show (a+p+s)%2=(a+s)%2 by omega],?_,?_⟩
  · intro h
    simp only [east,west,diff,field,Nat.add_zero,h,show (a+p)%4=2 by omega]
    decide +kernel
  · intro h
    simp only [east,west,diff,field,Nat.add_zero,h,show (a+p)%4=3 by omega,
      show (a+1)%4=2 by omega,show (a+p+1)%4=0 by omega]
    decide +kernel

/-- One finite seed can reproduce the ether through any assigned spacetime
window while BOTH outward-moving collars agree with the genuine singleton at
all future ages. The starting singleton reference age is any B>H+W+R. -/
theorem with_edges (H W R B : Nat) (room : H+W+R<B) :
    ∃ v : Int→Bool,(∀x,x< -(B:Int) ∨ (B:Int)<x → v x=false) ∧
      (∀t≤H,∀x:Int,-(W:Int)≤x → x≤W → evol v t x=field t x) ∧
      (∀t : Nat,∀x:Int,x≤ -(B:Int)-t+R ∨ (B:Int)+t-R≤x →
        evol v t x=cell (B+t) x) := by
  let K:Int:=(H+W:Nat)
  let v (x:Int):=if -K≤x ∧ x≤K then field 0 x else cell B x
  have solo (t : Nat) (x : Int) : evol (cell B) t x=cell (B+t) x := by
    have eq : evol seed B=cell B := funext (evol_seed B)
    rw [←eq,←CounterLift.shift,evol_seed]
  refine ⟨v,?_,?_,?_⟩
  · intro x outside
    dsimp only [v]
    rw [ite_eq_right (by dsimp [K];omega : ¬(-K≤x ∧ x≤K))]
    rcases outside with l|r
    · exact cell_eq_false_of_lt _ _ l
    · exact Rule30Diagonals.cell_eq_false_of_gt _ _ r
  · intro t tbound x lo hi
    apply Eq.trans (CounterLift.light v (field 0) t x ?_) (orbit _ _)
    intro z left right
    exact ite_eq_left ⟨by dsimp [K];omega,by dsimp [K];omega⟩
  · intro t x front
    apply Eq.trans (CounterLift.light v (cell B) t x ?_) (solo _ _)
    intro z left right
    exact ite_eq_right (by dsimp [K];omega)

end Rule30Submission.TimingEther
