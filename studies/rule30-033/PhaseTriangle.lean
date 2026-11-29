import MultiReset

namespace Rule30Submission.PhaseTriangle
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission

/-- The history of the center on the west side and two exposed cells per
tick on the east side determine the whole triangular patch between them. -/
theorem fill (f g : Int→Bool) (h : Nat)
    (centers : ∀ t<h, evol f t 0=evol g t 0)
    (sides : ∀ t<h,∀ x : Nat,t+1≤x → x≤t+2 → evol f t x=evol g t x) :
    ∀ t≤h,∀ x : Nat,0<x → x≤t → evol f t x=evol g t x := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro room x pos hx
    have old (n : Nat) (hn : n≤t+2) : evol f t n=evol g t n := by
      by_cases z : n=0
      · subst n; exact centers t (by omega)
      by_cases small : n≤t
      · exact ih (by omega) n (by omega) small
      · exact sides t (by omega) n (by omega) hn
    change rule (evol f t ((x:Int)-1)) (evol f t x) (evol f t ((x:Int)+1)) =
           rule (evol g t ((x:Int)-1)) (evol g t x) (evol g t ((x:Int)+1))
    rw [show (x:Int)-1=((x-1:Nat):Int) by omega,old (x-1) (by omega),old x (by omega)]
    exact congrArg _ (old (x+1) (by omega))

/-- An anchored nonlinear inverse constrains h independent leading cells.
Two realizations with the same h past center bits and the same marked
eastern suffix give exactly the same first h terminal eastern cells. -/
theorem separate (f g : Int→Bool) (h : Nat) (s b phase : Int)
    (start : (h:Int)+2≤s) (margin : s+3*(h:Int)≤b)
    (centers : ∀ t<h,evol f t 0=evol g t 0)
    (same : ∀ x,(h:Int)+1≤x → x≤b → evol f h x=evol g h x)
    (mark : ∀ x,s≤x → x≤b → evol f h x=MultiReset.checker phase x) :
    ∀ i : Fin h, evol f h (i.val+1:Nat)=evol g h (i.val+1:Nat) := by
  have anc := MultiReset.ancestors (evol f) (evol g) (fun _ _=>rfl) (fun _ _=>rfl)
    h ((h:Int)+1) s b phase margin same mark
  have sides (t : Nat) (ht : t<h) (x : Nat) (lo : t+1≤x) (hi : x≤t+2) :
      evol f t x=evol g t x := by
    have eq := anc (h-t) (by omega) x (by omega) (by omega)
    simpa only [show h-(h-t)=t by omega] using eq
  intro i
  exact fill f g h centers sides h le_rfl (i.val+1) (by omega) (by have := i.isLt; omega)

end Rule30Submission.PhaseTriangle
