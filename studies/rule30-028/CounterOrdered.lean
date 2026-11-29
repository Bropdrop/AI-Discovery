import CounterProbe

namespace Rule30Submission.CounterOrdered
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift Rule30Submission.CounterProbe
open Rule30Submission.CounterCone Rule30Submission.SourceMemory Rule30Submission.MovingPoly
open Rule30Submission.Scale Rule30Submission.Interior

private theorem read_zero (n t : Nat) (f : Bool → Bool → Nat → Bool)
    (h : ∀ s, 2*s≤n → mix (fun a b => f a b (t+s))=false) :
    mix (fun a b => action n (f a b) t)=false := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => exact h 0 (by omega)
  | one => exact h 0 (by omega)
  | more n ih jh =>
    change mix (fun a b => xor (action (n+1) (f a b) t)
      (xor (action n (f a b) (t+1)) (action n (f a b) t)))=false
    rw [plus,plus,jh t (fun s e => h s (by omega)),ih (t+1) (fun s e => by
      simpa only [show t+1+s=t+(s+1) by omega] using h (s+1) (by omega)),ih t (fun s e => h s (by omega))]
    rfl

theorem seam_mix (w : Nat) (hw : 2≤w) :
    let A:=18+(w+1)
    mix (fun a b => seamFor (seed A w a b) (w-1) A)=false := by
  let A:=18+(w+1)
  change mix (fun a b => seamFor (seed A w a b) (w-1) A)=false
  have mirror (dep s : Nat) (h : s<w) (hdep : dep=A ∨ dep+1=A) :
      mix (fun a b => mir (seed A w a b) dep (A+s))=false := by
    unfold mir
    rw [plus,early_cell _ _ _ _ h (by omega) (by omega),early_cell _ _ _ _ h (by omega) (by omega)]
    rfl
  unfold seamFor
  rw [plus,plus,read_zero (w-1+1) A _ (fun s hs => mirror _ s (by omega) (by dsimp [A]; omega)),
    read_zero (w-1) (A+1) _ (fun s hs => by
      simpa only [show A+1+s=A+(1+s) by omega] using mirror (20+(w-1)) (1+s) (by omega) (by dsimp [A]; omega)),
    read_zero (w-1) A _ (fun s hs => mirror _ s (by omega) (by dsimp [A]; omega))]
  rfl

private def pulse (N t : Nat) (x : Int) := decide (t=N ∧ x=0)

private theorem zeroed (w t : Nat) (x : Int) : response (fun _ _ => false) w t x=false := by
  induction w using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,jh,ih,Bool.xor_self]

private theorem before (w A N : Nat) (x : Int) (h : A+w≤N) :
    response (pulse N) w A x=false := by
  rw [←zeroed w A x]
  apply causal
  intro s y lo hi
  exact decide_eq_false (by omega : ¬(A+s=N ∧ y=0))

private theorem last (w A : Nat) : response (pulse (A+w)) (w+1) A 0=true := by
  induction w generalizing A with
  | zero => simp [response,pulse]
  | succ w ih =>
    rw [response,show A+(w+1)=A+1+w by omega,ih (A+1),before _ _ _ _ (by omega),before _ _ _ _ (by omega)]
    simp [pulse,show A≠A+1+w by omega]

private theorem linear (q : Bool → Bool → Nat → Field) (w t : Nat) (x : Int) :
    mix (fun a b => response (q a b) w t x) =
      response (fun s z => mix (fun a b => q a b s z)) w t x := by
  change xor (xor _ _) (xor _ _)=response
    (fun s => add (add (q false false s) (q true false s)) (add (q false true s) (q true true s))) w t x
  rw [Region.linear,Region.linear,Region.linear]

theorem core_mix (A w : Nat) (hw : 0<w) :
    mix (fun a b => response (cut (seed A w a b) A) (w+1) A 0)=true := by
  rw [linear,←last w A]
  apply causal
  intro s y l r
  change mix (fun a b => if |y|≤((A+s:Nat):Int)-A then bond (seed A w a b) (A+s) y else false) =
    decide (A+s=A+w ∧ y=0)
  by_cases e : s=w
  · have yy : y=0 := by omega
    subst s; subst y
    simp only [abs_zero,ite_eq_left (by omega : (0:Int)≤((A+w:Nat):Int)-A),terminal_bond A w hw]
    rfl
  · simp only [decide_eq_false (by omega : ¬(A+s=A+w ∧ y=0))]
    split
    · exact early_bond _ _ _ _ (by omega) (by omega) (by omega)
    · rfl

private theorem separate (f g : Bool → Bool → Bool) (hf : mix f=false) (hg : mix g=true) :
    ∃ a b c d, f a b=f c d ∧ g a b≠g c d := by
  revert hf hg f g
  decide

/-- At every width at least three, two genuine bounded seeds give precisely the
    ordered black/white restart edge and the same seam readout but opposite core
    response. The finite ancestors and their support may depend on width. -/
theorem ordered_counterexample (d : Nat) (hd : 3≤d) :
    let A:=18+d
    ∃ u v : Row, Bounded u ∧ Bounded v ∧
      evol u A (-(d:Int))=true ∧ evol v A (-(d:Int))=true ∧
      evol u A d=false ∧ evol v A d=false ∧
      seamFor u (d-2) A=seamFor v (d-2) A ∧
      response (cut u A) d A 0≠response (cut v A) d A 0 := by
  let w:=d-1
  let A:=18+d
  have eq : w+1=d := by dsimp [w]; omega
  have seam := seam_mix w (by dsimp [w]; omega)
  dsimp only at seam
  rw [eq,show w-1=d-2 by dsimp [w]; omega] at seam
  have core := core_mix A w (by dsimp [w]; omega)
  rw [eq] at core
  obtain ⟨a,b,c,e,s,g⟩ := separate _ _ seam core
  have edges (i j : Bool) : evol (seed A w i j) A (-(d:Int))=true ∧ evol (seed A w i j) A d=false := by
    have z := restart A w i j 0
    rw [Nat.add_zero] at z
    rw [z (-(d:Int)) (by omega) (by omega),z d (by omega) (by omega)]
    simp [evol,packet,show -(d:Int)= -(w:Int)-1 by omega,
      show (d:Int)≠ -(w:Int)-1 by omega,show (d:Int)≠ -(w:Int) by omega,show (d:Int)≠(w:Int) by omega]
  exact ⟨_,_,bounded A w a b,bounded A w c e,(edges a b).1,(edges c e).1,(edges a b).2,(edges c e).2,s,g⟩

end Rule30Submission.CounterOrdered
