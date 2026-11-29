import R034

namespace Rule30Submission.NoReset
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.ResetTail Rule30Submission.Collision Rule30Submission.CounterLift

/-- The spatial ring 11100 translates two sites west per tick.
The definition is on the full line, without a spatial boundary. -/
def wave (t : Nat) (x : Int) : Bool := decide ((x+2*(t:Int))%5<3)

theorem dynamics (t : Nat) (x : Int) :
    wave (t+1) x=rule (wave t (x-1)) (wave t x) (wave t (x+1)) := by
  let r:=(x+2*(t:Int))%5
  have hr : 0≤r ∧ r<5 := by dsimp [r]; omega
  unfold wave
  rw [show (x+2*((t+1:Nat):Int))%5=(r+2)%5 by dsimp [r]; omega,
    show (x-1+2*(t:Int))%5=(r-1)%5 by dsimp [r]; omega,
    show (x+1+2*(t:Int))%5=(r+1)%5 by dsimp [r]; omega]
  change decide ((r+2)%5<3)=rule (decide ((r-1)%5<3)) (decide (r<3)) (decide ((r+1)%5<3))
  obtain ⟨lo,hi⟩:=hr
  interval_cases r <;> decide

theorem actual (t : Nat) (x : Int) : evol (wave 0) t x=wave t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [evol,ih,ih,ih,dynamics]

theorem clock (t : Nat) (x : Int) : wave (t+5) x=wave t x := by
  unfold wave
  rw [show (x+2*((t+5:Nat):Int))%5=(x+2*(t:Int))%5 by omega]

theorem spatial (t : Nat) (x : Int) : wave t (x+5)=wave t x := by
  unfold wave
  rw [show (x+5+2*(t:Int))%5=(x+2*(t:Int))%5 by omega]

theorem least_period (q : Nat) (per : ∀ t,wave (t+q) 0=wave t 0) : 5∣q := by
  have table : ∀ p : Fin 5,
      (∀ t : Fin 5,wave ((t.val+p.val)%5) 0=wave t.val 0) → p.val=0 := by decide
  have normal (t : Nat) : wave (t%5) 0=wave t 0 :=
    Function.Periodic.map_mod_nat (f:=fun t=>wave t 0) (fun t=>clock t 0) t
  apply Nat.dvd_of_mod_eq_zero
  apply table ⟨q%5,by omega⟩
  intro t
  rw [Nat.add_mod_mod,normal,per]

/-- Adjacent black pairs genuinely fire on the two starting residues 0,1. -/
theorem bond (t : Nat) (x : Int) : (wave t x && wave t (x+1))=
    decide ((x+2*(t:Int))%5=0 ∨ (x+2*(t:Int))%5=1) := by
  let r:=(x+2*(t:Int))%5
  have lo : 0≤r := by dsimp [r]; omega
  have hi : r<5 := by dsimp [r]; omega
  unfold wave
  rw [show (x+1+2*(t:Int))%5=(r+1)%5 by dsimp [r]; omega]
  change (decide (r<3) && decide ((r+1)%5<3))=decide (r=0 ∨ r=1)
  interval_cases r <;> decide

/-- Between consecutive white sites every positive black run has length
exactly three. This excludes every inverse-reset word, even a single one. -/
theorem runs (t : Nat) (x : Int) (n : Nat) (positive : 0<n)
    (run : Reset (wave t) x n) : n=3 := by
  obtain ⟨start,stop,ones⟩:=run
  have first:=ones 0 positive
  simp only [wave,decide_eq_false_iff_not,decide_eq_true_eq,Nat.cast_zero,Int.add_zero] at start stop first
  have residue : (x+2*(t:Int))%5=4 := by omega
  by_contra ne
  by_cases short : n<3
  · omega
  · have fourth:=ones 3 (by omega)
    simp only [wave,decide_eq_true_eq,Nat.cast_ofNat] at fourth
    omega

theorem avoids (t : Nat) (x : Int) (a : Nat) : ¬Reset (wave t) x (3*a+1) := by
  intro yes
  have h:=runs t x (3*a+1) (by omega) yes
  omega

/-- A finite truncation has an arbitrarily old and wide exact spacetime
patch of the same wave. The seed may depend on the requested box. -/
theorem bounded_box (A H W : Nat) :
    ∃ v : Row, Bounded v ∧ ∀ t≤A+H,∀ x : Int,-(W:Int)≤x → x≤W →
      evol v t x=wave t x := by
  let R:=A+H+W
  let v : Row:=fun y=>if -(R:Int)≤y ∧ y≤R then wave 0 y else false
  refine ⟨v,⟨R,fun y off=>ite_eq_right (by omega)⟩,?_⟩
  intro t cap x west east
  exact (light v (wave 0) t x (fun z a b=>ite_eq_left (by dsimp [R]; omega))).trans (actual t x)

end Rule30Submission.NoReset
