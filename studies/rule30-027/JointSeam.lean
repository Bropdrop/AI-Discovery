import Joined

namespace Rule30Submission.JointSeam
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.MovingPoly Rule30Submission.Flux Rule30Submission.Joined

-- B_d and H_d are the two weights on the inner boundary diagonals, with time stride s.
def first (s d : Nat) (f : Nat → Bool) (t : Nat) := read s (d-1) f t

def second (s d : Nat) (f : Nat → Bool) (t : Nat) :=
  xor (read s (d-2) f (t+s)) (read s (d-2) f t)

private theorem first_double (s d : Nat) (pos : 1≤d) (f : Nat → Bool) (t : Nat) :
    first s (2*d) f t = first (2*s) d f t := by
  simpa only [first,show 2*d-1=2*(d-1)+1 by omega] using (read_pair s (d-1) f t).1

private theorem second_double (s d : Nat) (pos : 2≤d) (f : Nat → Bool) (t : Nat) :
    second s (2*d) f t = xor (second (2*s) d f t)
      (xor (first (2*s) d f (t+s)) (first (2*s) d f t)) := by
  simp only [second,first,show 2*d-2=2*(d-2)+2 by omega,(read_pair _ _ _ _).2,
    show d-2+1=d-1 by omega,show t+s+s=t+2*s by omega]
  simp [Bool.xor_left_comm,Bool.xor_comm]

-- The number of dyadic age offsets below the top-scale read grows by one per doubling.
def taps (r gap : Nat) (g : Nat → Bool) (t : Nat) : Bool :=
  match r with
  | 0 => false
  | n+1 => xor (xor (g (t+gap)) (g t)) (taps n (2*gap) g t)

private theorem base_scale (s m r : Nat) (hm : 1≤m) (f : Nat → Bool) (t : Nat) :
    first s (2^r*m) f t=first (s*2^r) m f t := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [show 2^(r+1)*m=2*(2^r*m) by rw [Nat.pow_succ]; ring,
      first_double _ _ (by have := Nat.two_pow_pos r; nlinarith) _ _,ih,show 2*s*2^r=s*2^(r+1) by rw [Nat.pow_succ]; ring]

theorem scaled (s m r : Nat) (hm : 2≤m) (f : Nat → Bool) (t : Nat) :
    second s (2^r*m) f t=xor (second (s*2^r) m f t)
      (taps r s (first (s*2^r) m f) t) := by
  induction r generalizing s with
  | zero => simp [taps]
  | succ r ih =>
    have wide : 2≤2^r*m := by have := Nat.two_pow_pos r; nlinarith
    rw [show 2^(r+1)*m=2*(2^r*m) by rw [Nat.pow_succ]; ring,
      second_double _ _ wide,ih,base_scale _ m r (by omega),base_scale _ m r (by omega),
      show 2*s*2^r=s*2^(r+1) by rw [Nat.pow_succ]; ring,taps]
    simp [Bool.xor_left_comm,Bool.xor_comm]

-- d can be taken in any required progression by making the fixed base m a qualifying width.
theorem actual (m r : Nat) (hm : 2≤m) :
    let d := 2^r*m
    let A := 18+d
    seam (d-2) A = xor (first (2^r) m (difference (A-1)) A)
      (xor (second (2^r) m (difference A) A) (taps r 1 (first (2^r) m (difference A)) A)) := by
  dsimp only
  have wide : 2≤2^r*m := by have := Nat.two_pow_pos r; nlinarith
  unfold seam
  rw [show 19+(2^r*m-2)=18+2^r*m-1 by omega,show 20+(2^r*m-2)=18+2^r*m by omega,
    show 2^r*m-2+1=2^r*m-1 by omega]
  change xor (first 1 (2^r*m) _ _) (second 1 (2^r*m) _ _) = _
  rw [base_scale _ m r (by omega),scaled _ _ r hm,Nat.one_mul]

def radial (A gap : Nat) := xor (cell (A+gap) (gap:Int)) (cell (A+gap) (-(gap:Int)))

def sample (r gap A : Nat) : Bool :=
  match r with
  | 0 => false
  | n+1 => xor (radial A gap) (sample n (2*gap) A)

private theorem diag (A gap : Nat) : difference A (A+gap)=radial A gap := by
  simp [difference,R,D,radial]

private theorem centered (A : Nat) : difference A A=false := by
  simp [difference,R,D]

private theorem clean (r gap A : Nat) : taps r gap (difference A) A=sample r gap A := by
  induction r generalizing gap with
  | zero => rfl
  | succ r ih => rw [taps,sample,diag,centered,Bool.xor_false,ih]

theorem dyadic (r : Nat) :
    let d := 2^r*2
    let A := 18+d
    seam (d-2) A = xor (difference (A-1) A) (xor (radial A (2^r)) (sample r 1 A)) := by
  dsimp only
  have h := actual 2 r (by decide)
  dsimp only at h
  rw [h]
  change xor _ (xor (xor (difference _ (_+2^r)) (difference _ _))
    (taps r 1 (difference _) _)) = _
  rw [centered,Bool.xor_false,diag,clean]
  rfl

-- The increment across one moving-shell step is computed from the actual outer
-- right pair and the gated left pair. Only the left term samples the inner shell.
def increment (A s : Nat) :=
  let t := A+s
  xor (cell t ((s:Int)+1) || cell t ((s:Int)+2))
    (xor (cell t (-(s:Int)-2)) (cell t (-(s:Int)-1) && !cell t (-(s:Int))))

theorem nonlinear_step (A s : Nat) :
    radial A (s+1)=xor (radial A s) (increment A s) := by
  unfold radial increment
  rw [show A+(s+1)=A+s+1 by omega]
  change xor (rule _ _ _) (rule _ _ _)=_
  simp only [Nat.cast_succ,show -((s:Int)+1)= -(s:Int)-1 by omega]
  simp only [add_sub_cancel_right,sub_add_cancel,show (s:Int)+1+1=(s:Int)+2 by omega,
    show -(s:Int)-1-1= -(s:Int)-2 by omega]
  exact (by decide : ∀ a b c d e f : Bool,
    xor (rule a b c) (rule d e f) =
    xor (xor a f) (xor (b || c) (xor d (e && !f)))) _ _ _ _ _ _

-- A white pair translating at speed +1 for n ticks forces 2n initial white cells.
-- This uses the actual nonlinear update in the reverse direction.
private theorem extend_zeros (t : Nat) (p : Int) (n : Nat)
    (h₀ : cell t p=false) (h₁ : cell t (p+1)=false)
    (next : ∀ j<n, cell (t+1) (p+1+(j:Int))=false) :
    ∀ j<n+2, cell t (p+(j:Int))=false := by
  induction n with
  | zero =>
    intro j hj
    have : j=0 ∨ j=1 := by omega
    rcases this with rfl|rfl <;> simpa using (by assumption : cell t _=false)
  | succ n ih =>
    have old := ih (fun j h => next j (by omega))
    intro j hj
    by_cases small : j<n+2
    · exact old j small
    have atEnd := next n (by omega)
    change rule (cell t (p+1+(n:Int)-1)) (cell t (p+1+(n:Int))) (cell t (p+1+(n:Int)+1))=false at atEnd
    rw [show p+1+(n:Int)-1=p+n by omega,show p+1+(n:Int)=p+((n+1:Nat):Int) by omega,
      old n (by omega),old (n+1) (by omega)] at atEnd
    simpa only [show p+((n+1:Nat):Int)+1=p+(j:Int) by omega,rule,Bool.false_or,Bool.false_xor] using atEnd

private theorem initial_strip (t : Nat) (p : Int) (n : Nat)
    (h : ∀ j<n, (cell (t+j) (p+(j:Int)) || cell (t+j) (p+(j:Int)+1))=false) :
    ∀ i<2*n, cell t (p+(i:Int))=false := by
  induction n generalizing t p with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := Bool.or_eq_false_iff.mp (h 0 (by omega))
    have a' : cell t p=false := by simpa using a
    have b' : cell t (p+1)=false := by simpa using b
    have next := ih (t+1) (p+1) (by
      intro j hj
      simpa only [show t+1+j=t+(j+1) by omega,show p+1+(j:Int)=p+((j+1:Nat):Int) by omega] using
        h (j+1) (by omega))
    intro i hi
    exact extend_zeros t p (2*n) a' b' next i (by omega)

-- Independent local consequence in the actual seam: the eastern front cannot
-- keep its restart value at every consecutive age up to the last dyadic sample.
theorem eastern_switch (d : Nat) (wide : 256≤d) (phase : 256∣d) :
    ∃ s, 1≤s ∧ 2*s+2≤d ∧
      cell (18+d+s) (s:Int) ≠ cell (18+d+s+1) ((s:Int)+1) := by
  by_contra! same
  let n := d/2-1
  have zero : ∀ j<n, (cell (18+d+1+j) (2+(j:Int)) || cell (18+d+1+j) (2+(j:Int)+1))=false := by
    intro j hj
    have h := same (1+j) (by omega) (by dsimp [n] at hj; omega)
    change cell (18+d+(1+j)) ((1+j:Nat):Int) = rule _ _ _ at h
    rw [show ((1+j:Nat):Int)+1-1=((1+j:Nat):Int) by omega] at h
    have gate := (by decide : ∀ a b c : Bool, a=rule a b c → (b || c)=false) _ _ _ h
    simpa only [show 18+d+(1+j)=18+d+1+j by omega,
      show ((1+j:Nat):Int)+1=2+(j:Int) by omega] using gate
  have zeros := initial_strip _ (2:Int) n zero (d-4) (by dsimp [n]; omega)
  have bond := Rule30Submission.Live21.live d phase
  change (cell (18+d+1) (((18+d+1:Nat):Int)-21) && _)=true at bond
  have hit := (Bool.and_eq_true_iff.mp bond).1
  rw [show ((18+d+1:Nat):Int)-21=2+((d-4:Nat):Int) by omega,zeros] at hit
  contradiction

end Rule30Submission.JointSeam
