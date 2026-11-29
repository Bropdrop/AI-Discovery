import Gap

namespace Rule30Submission.AlternatingReturn
open Ruliology.CellularAutomata Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.RootGap

/-- The mask is one on black center ticks; g gives the actual eastern reading
on the intervening white ticks. Ages here are relative to a black-phase launch. -/
def interleave (g : Nat → Bool) (n : Nat) : Bool := if n%2=0 then true else g (n/2)

/-- Exact number of gate samples required for either starting phase e. -/
theorem compressed (g : Nat → Bool) (i j e n : Nat) (phase : e≤1) :
    (∀ s<n, interleave g (2*i+e+s)=interleave g (2*j+e+s)) ↔
    (∀ h<(n+e)/2, g (i+h)=g (j+h)) := by
  constructor
  · intro mask h hh
    have v := mask (2*h+1-e) (by omega)
    simpa only [interleave,show (2*i+e+(2*h+1-e))%2≠0 by omega,
      show (2*j+e+(2*h+1-e))%2≠0 by omega,ite_false,
      show (2*i+e+(2*h+1-e))/2=i+h by omega,show (2*j+e+(2*h+1-e))/2=j+h by omega] using v
  · intro eq s hs
    by_cases even : (e+s)%2=0
    · simp only [interleave,show (2*i+e+s)%2=0 by omega,show (2*j+e+s)%2=0 by omega,ite_true]
    · simp only [interleave,show (2*i+e+s)%2≠0 by omega,show (2*j+e+s)%2≠0 by omega,ite_false,
        show (2*i+e+s)/2=i+(e+s)/2 by omega,show (2*j+e+s)/2=j+(e+s)/2 by omega]
      apply eq _ (by omega)

/-- An actual finite gate return suffices at an arbitrary alternating onset.
No periodicity of the gate is assumed. -/
theorem alternating_root (x : Int → Bool) (S i j e : Nat) (phase : e≤1) (ij : i<j) (anchor : x 0=true)
    (drive : ∀ n, evol x (S+n) 0=decide (n%2=0))
    (copied : ∀ h<j+S/2+e, evol x (S+2*(i+h)+1) 1=evol x (S+2*(j+h)+1) 1) :
    ∃ d : Nat, 0<d ∧ d≤2*(S+2*j+e) ∧ x (-(d:Int))=true := by
  let g (h : Nat) := evol x (S+2*h+1) 1
  have gate (n : Nat) : orCol x 0 (S+n)=interleave g n := by
    unfold orCol interleave;rw [drive]
    by_cases p : n%2=0
    · simp [p]
    · simp only [p,decide_false,Bool.false_or,ite_false,Int.zero_add]
      exact congrArg (fun v => evol x v 1) (by omega : S+n=S+2*(n/2)+1)
  let A := S+2*i+e
  let B := S+2*j+e
  have key := finite_return x A B 0 (by dsimp [A,B];omega) anchor
  simp only [Nat.zero_add] at key
  apply key
  · intro s _
    rw [show A+s=S+(2*i+e+s) by dsimp [A];omega,show B+s=S+(2*j+e+s) by dsimp [B];omega,drive,drive,
      show (2*i+e+s)%2=(2*j+e+s)%2 by omega]
  · intro s hs
    rw [show A+s=S+(2*i+e+s) by dsimp [A];omega,show B+s=S+(2*j+e+s) by dsimp [B];omega,gate,gate]
    apply (compressed g i j e B phase).mpr _ s (by omega)
    intro h hh;exact copied h (by dsimp [B] at hh;omega)

/-- The prior finite-strip model has span < 2p+90. This bound alone forbids
*every* adequate finite return once the earlier sample, onset and phase exceed its overlap allowance. -/
theorem bounded_overlap_obstruction (g : Nat → Bool)
    (limit : ∀ s l p : Nat, 0<p → (∀ t, s≤t → t+p≤s+l → g (t+p)=g t) → l<2*p+90)
    (S i j e : Nat) (late : 90 < i+S/2+e) (ij : i<j) (phase : e≤1) :
    ¬ ∀ s<S+2*j+e, interleave g (2*i+e+s)=interleave g (2*j+e+s) := by
  intro mask
  let N := (S+2*j+e+e)/2
  have h := (compressed g i j e (S+2*j+e) phase).mp mask
  let p := j-i
  let l := p+N-1
  have bound := limit i l p (by dsimp [p];omega) (fun t lo hi => by
    have k := h (t-i) (by dsimp [l,p,N] at hi ⊢;omega)
    simpa only [show i+(t-i)=t by omega,show j+(t-i)=t+p by dsimp [p];omega] using k.symm)
  dsimp [l,p,N] at bound
  omega

end Rule30Submission.AlternatingReturn
