import AncestralTest

namespace Rule30Submission.AncestralSymmetric
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.AncestralTest

def balanced (f : Nat→Field) (t : Nat) (x : Int) :=
  xor (xor (f (t+4) x) (f t x)) (xor (f (t+2) (x-2)) (f (t+2) (x+2)))

private theorem pair (f : Nat→Field) (t : Nat) (x : Int) :
    defect (defect f) t x=xor (f (t+2) x) (f t (x-2)) := by
  simp only [defect,show x-1-1=x-2 by omega]
  exact (by decide : ∀ a b c : Bool, xor (xor a b) (xor b c)=xor a c) _ _ _

theorem symmetric_stripes (m t : Nat) (x : Int) : balanced (AncestralRays.rays m) t x=false := by
  have a:=stripe_second m (t+2) x
  have b:=stripe_second m t (x+2)
  rw [pair] at a b
  simp only [balanced,show t+2+2=t+4 by omega,show x+2-2=x by omega] at *
  exact (by decide : ∀ a b c d : Bool, xor a c=false → xor d b=false →
    xor (xor a b) (xor c d)=false) _ _ _ _ a b

private theorem run_add (a b : Field) (n : Nat) (x : Int) :
    run (add a b) n x=xor (run a n x) (run b n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [run,L,three,ih,Bool.xor_left_comm,Bool.xor_comm]

private theorem forward (a : Field) (n : Nat) (x : Int) :
    run (L a) n x=run a (n+1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [run,L,three,ih]

/-- All four terms are at the stationary center. The second index is age
    since isolating the named source row and letting it evolve under Rule 150. -/
theorem time_only (f : Nat→Field) (t n : Nat) :
    run (balanced f t) n 0 =
      xor (xor (run (f (t+4)) n 0) (run (f t) n 0))
        (xor (run (f (t+2)) (n+2) 0) (run (f (t+2)) n 0)) := by
  have two (v : Field) (x : Int) : xor (v (x-2)) (v (x+2))=xor (L (L v) x) (v x) := by
    simp [L,three,show x-1-1=x-2 by omega,show x+1+1=x+2 by omega,
      Bool.xor_left_comm,Bool.xor_comm]
  have eqn : balanced f t=add (add (f (t+4)) (f t)) (add (L (L (f (t+2)))) (f (t+2))) := by
    funext z; exact congrArg (xor (xor (f (t+4) z) (f t z))) (two _ z)
  rw [eqn,run_add,run_add,run_add,forward,forward]

private theorem west_clock (n j : Nat) (hj : j≤4) : D j (6+n)=D j (4+n) := by
  induction n generalizing j with
  | zero => interval_cases j <;> decide +kernel
  | succ n ih =>
    have a : 6+(n+1)=6+n+1 := by omega
    have b : 4+(n+1)=4+n+1 := by omega
    rw [a,b]
    rcases j with _|j
    · rw [D_zero,D_zero]
    rcases j with _|j
    · rw [D_one,D_one]
    · rw [D_step,D_step,ih j (by omega),ih (j+1) (by omega),ih (j+2) hj]

private theorem right_clock (t : Nat) : R 3 (t+2)=!R 3 t := by
  have a:=R_step 1 t
  have b:=R_step 1 (t+1)
  change R 3 (t+1)=xor (R 3 t) (R 2 t || R 1 t) at a
  change R 3 (t+2)=xor (R 3 (t+1)) (R 2 (t+1) || R 1 (t+1)) at b
  simp only [R_two_eq_one,Bool.or_self,R_one_succ] at a b
  rw [b,a]; cases R 3 t <;> cases R 1 t <;> rfl

private theorem west3 (n : Nat) : Q n (3-(n:Int))=(D 3 n && D 4 n) := by
  simp only [Q,D,Nat.cast_ofNat,show 3-(n:Int)+1=4-n by omega]

private theorem east3 (n : Nat) : Q n ((n:Int)-3)=(R 3 n && R 2 n) := by
  simp only [Q,R,Nat.cast_ofNat,show (n:Int)-3+1=n-2 by omega]

private theorem outside (t : Nat) (x : Int) (h : x< -(t:Int) ∨ (t:Int)≤x) : Q t x=false := by
  rcases h with w|e
  · rw [Q,cell_eq_false_of_lt _ _ w,Bool.false_and]
  · rw [Q,cell_eq_false_of_gt t (x+1) (by omega),Bool.and_false]

private theorem shell_bits (s : Nat) (large : 4≤s) (odd : s%2=1) :
    balanced Q s (-((s+1:Nat):Int))=false ∧ balanced Q s (s+1:Nat)=true := by
  have w (j : Nat) (small : j≤4) : D j (s+4)=D j (s+2) := by
    have e:=west_clock (s-2) j small
    rwa [show 6+(s-2)=s+4 by omega,show 4+(s-2)=s+2 by omega] at e
  have e2 : R 2 (s+2)=true := by rw [R_two_eq_one,R_one_eq,show (s+2)%2=1 by omega]; rfl
  have e4 : R 2 (s+4)=true := by rw [R_two_eq_one,R_one_eq,show (s+4)%2=1 by omega]; rfl
  constructor
  · rw [balanced,outside s _ (Or.inl (by omega)),outside (s+2) (-((s+1:Nat):Int)-2) (Or.inl (by omega)),
        show -((s+1:Nat):Int)=3-(s+4:Nat) by omega,west3,
        show 3-(s+4:Nat)+2=3-((s+2:Nat):Int) by omega,west3,w 3 (by decide),w 4 (by decide)]
    simp
  · rw [balanced,outside s _ (Or.inr (by omega)),outside (s+2) ((s+1:Nat)+2) (Or.inr (by omega)),
        show ((s+1:Nat):Int)=(s+4:Nat)-3 by omega,east3,
        show (s+4:Nat)-3-2=((s+2:Nat):Int)-3 by omega,east3,e2,e4]
    have e:=right_clock (s+2)
    rw [show s+2+2=s+4 by omega] at e
    rw [e]; cases R 3 (s+2) <;> rfl

private theorem boxed (t : Nat) (x : Int) (out : x< -((t+4:Nat):Int) ∨ (t+4:Nat)<x) :
    balanced Q t x=false := by
  rw [balanced,outside _ _ (by omega),outside _ _ (by omega),outside _ _ (by omega),outside _ _ (by omega)]
  rfl

private theorem diff (P t : Nat) (x : Int) :
    balanced (lagged P) t x=xor (balanced Q (t+P) x) (balanced Q t x) := by
  simp only [balanced,lagged,show t+4+P=t+P+4 by omega,show t+2+P=t+P+2 by omega]
  simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

/-- For any lag of at least four and every sufficiently late odd phase of
    the older singleton row, the stationary four-term filtered frozen trace
    is nonperiodic even though it vanishes identically on stripe controls. -/
theorem stationary_survives (P t : Nat) (large : 4≤P) (odd : (t+P)%2=1) :
    ¬ EventuallyPeriodic (fun n=>run (balanced (lagged P) t) n 0) := by
  apply bounded_asymmetry _ (t+P+4) (t+P+1)
  · obtain ⟨a,b⟩:=shell_bits (t+P) (by omega) odd
    rw [shell,diff,diff,a,b,boxed t _ (Or.inl (by omega)),boxed t _ (Or.inr (by omega))]
    rfl
  · intro j hj
    rw [shell,diff,diff,boxed (t+P) _ (Or.inl (by omega)),boxed (t+P) _ (Or.inr (by omega)),
      boxed t _ (Or.inl (by omega)),boxed t _ (Or.inr (by omega))]
    rfl

end Rule30Submission.AncestralSymmetric
