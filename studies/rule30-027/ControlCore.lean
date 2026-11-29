import Interior

namespace Rule30Submission.ControlCore
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Interior
open Rule30Submission.PeriodEcho

private def selected (inner : Bool) (A t : Nat) : Field := fun x =>
  if decide (|x|≤(t:Int)-A)=inner then Q t x else false

private def clip (K s v : Nat) :=
  ((v >>> (K-s)) % 2^(2*s+1)) <<< (K-s)
private theorem clip_bit (K s v i : Nat) (room : s≤K) :
    (clip K s v).testBit i =
    (decide (|(i:Int)-K|≤(s:Int)) && v.testBit i) := by
  simp only [clip,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,abs_le]
  by_cases left : K-s≤ i
  · by_cases right : i≤K+s
    · simp [left,show i-(K-s)<2*s+1 by omega,show K-s+(i-(K-s))=i by omega,
        show -(s:Int)≤(i:Int)-K by omega,show (i:Int)-K≤(s:Int) by omega]
    · simp [left,show ¬i-(K-s)<2*s+1 by omega,show ¬(i:Int)-K≤(s:Int) by omega]
  · simp [left, show ¬ -(s:Int)≤(i:Int)-K by omega]

private def packed (inner : Bool) (K A : Nat) : Nat → Nat × Nat
  | 0 => (Rule30Window.row K A,0)
  | n+1 =>
    let (r,z) := packed inner K A n
    let q := r &&& (r >>> 1)
    let inside := clip K n q
    (Rule30Window.stepRow r,(z <<< 1) ^^^ (z ^^^ (z >>> 1)) ^^^ (if inner then inside else q ^^^ inside))

private theorem raw (inner : Bool) (K A n : Nat) : (packed inner K A n).1=Rule30Window.row K (A+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Rule30Window.stepRow (packed inner K A n).1=_
    rw [ih]; rfl

private abbrev source (inner : Bool) (A : Nat) (s : Nat) := selected inner A (A+s)

private theorem bit_spec (inner : Bool) (K A n i : Nat) (room : A+n≤K) (safe : n≤ i) :
    (packed inner K A n).2.testBit i=integrate (source inner A) n ((i:Int)-K) := by
  induction n generalizing i with
  | zero => simp [packed,integrate]
  | succ n ih =>
    change (((packed inner K A n).2 <<< 1) ^^^ ((packed inner K A n).2 ^^^ ((packed inner K A n).2 >>> 1)) ^^^
      (if inner then clip K n _ else _ ^^^ clip K n _)).testBit i=_
    cases inner <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,Nat.testBit_xor,Nat.testBit_and,
        Nat.testBit_shiftLeft,Nat.testBit_shiftRight,clip_bit K n _ _ (by omega),decide_eq_true (by omega : 1≤ i),
        Bool.true_and,raw,Rule30Window.row_testBit K (A+n) (by omega),
        ih _ (by omega) (by omega : n≤ i-1),ih _ (by omega) (by omega : n≤ i),
        ih _ (by omega) (by omega : n≤1+i),integrate,add,L,three,source,selected,Q,
        show ((i-1:Nat):Int)-K=(i:Int)-K-1 by omega,
        show ((1+i:Nat):Int)-K=(i:Int)-K+1 by omega,
        show ((A+n:Nat):Int)-A=(n:Int) by omega] <;>
      by_cases r : |(i:Int)-K|≤(n:Int) <;> simp [r]

private theorem later (q : Nat → Field) (A j t : Nat) (x : Int) :
    response (fun s => q (A+s)) j t x=response q j (A+t) x := by
  induction j using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp [response,ih,jh,Nat.add_assoc]

-- A packed row of temporal coefficients, updated by the Dickson recurrence.
private def coeff : Nat → Nat × Nat
  | 0 => (0,3)
  | d+1 =>
    let (a,b) := coeff d
    (b, (b <<< 1) ^^^ b ^^^ a)

private def dot (v : Nat) (f : Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | n+1 => xor (dot v f t n) (v.testBit n && f (t+n))

private theorem dot_xor (a b n : Nat) (f : Nat → Bool) (t : Nat) :
    dot (a ^^^ b) f t n=xor (dot a f t n) (dot b f t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,dot,dot,ih,Nat.testBit_xor]
    exact (by decide : ∀ l r a b c : Bool,xor (xor l r) (xor a b && c)=xor (xor l (a && c)) (xor r (b && c))) _ _ _ _ _

private theorem dot_shift (v n : Nat) (f : Nat → Bool) (t : Nat) :
    dot (v <<< 1) f t (n+1)=dot v f (t+1) n := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,dot]
    simp [Nat.testBit_shiftLeft,show t+(n+1)=t+1+n by omega]

private theorem high (d i : Nat) (gt : d< i) : (coeff d).1.testBit i=false := by
  induction d using Nat.twoStepInduction generalizing i with
  | zero => simp [coeff]
  | one =>
    change (3:Nat).testBit i=false
    apply Nat.testBit_eq_false_of_lt
    exact lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  | more d ih jh =>
    change (((coeff (d+1)).1 <<< 1) ^^^ (coeff (d+1)).1 ^^^ (coeff d).1).testBit i=false
    simp [Nat.testBit_xor,Nat.testBit_shiftLeft,ih i (by omega),jh i (by omega),jh (i-1) (by omega)]

private theorem extend_dot (d n : Nat) (hd : d<n) (f : Nat → Bool) (t : Nat) :
    dot (coeff d).1 f t (n+1) = dot (coeff d).1 f t n := by
  rw [dot,high d n hd]; simp

private theorem echo_dot (d : Nat) (f : Nat → Bool) (t : Nat) :
    echo d f t=dot (coeff d).1 f t (d+1) := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => simp [echo,coeff,dot,Bool.xor_comm,show (3:Nat).testBit 1=true by decide]
  | more d ih jh =>
    change echo (d+2) f t = dot (((coeff (d+1)).1 <<< 1) ^^^ (coeff (d+1)).1 ^^^ (coeff d).1) f t (d+2+1)
    rw [echo,dot_xor,dot_xor,dot_shift,extend_dot (d+1) (d+2) (by omega),
      extend_dot d (d+2) (by omega),extend_dot d (d+1) (by omega),ih,jh,jh]

private theorem dot_match (v n : Nat) (f g : Nat → Bool)
    (same : ∀ i, i<n → f i=g i) : dot v f 0 n=dot v g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [dot,Nat.zero_add,same n (by omega),ih (fun i hi => same i (by omega))]

private def eval (inner : Bool) (d : Nat) : Bool :=
  let A := 18+d
  let K := A+d
  dot (coeff d).1 (fun i => (packed inner K A i).2.testBit K) 0 (d+1)

private theorem eval_spec (inner : Bool) (d : Nat) :
    eval inner d=response (selected inner (18+d)) d (18+d) 0 := by
  let A := 18+d
  let K := A+d
  have e := green (source inner A) d 0 0
  simp only [boundary,integrate,Bool.false_xor,Bool.xor_false] at e
  rw [echo_dot] at e
  change _ = response (fun s => selected inner A (A+s)) d 0 0 at e
  rw [later] at e
  simp only [Nat.add_zero] at e
  unfold eval
  rw [←e]
  apply dot_match
  intro i hi
  simpa only [Int.sub_self] using bit_spec inner K A i K (by dsimp [K]; omega) (by dsimp [K]; omega)

private theorem outer_strip (d : Nat) (wide : 2≤d) :
    response (selected false (18+d)) d (18+d) 0=response (Rule30Submission.Joined.strip (d-2)) d (18+d) 0 := by
  apply causal
  intro s y h₁ h₂
  have cap : |y|+(s:Int)<d := by
    by_cases e : 0≤y
    · rw [abs_of_nonneg e]; omega
    · rw [abs_of_neg (by omega : y<0)]; omega
  rw [strip_site _ _ _ (by omega)]
  unfold selected
  by_cases e : |y|≤(s:Int)
  · rw [decide_eq_true (by omega : |y|≤((18+d+s:Nat):Int)-(18+d:Nat)),
       ite_eq_right (by decide : ¬true=false),ite_eq_right (by omega : ¬(((18+d+s:Nat):Int)-(19+(d-2):Nat)≤|y| ∧ |y|≤((18+d+s:Nat):Int)-19))]
  · rw [decide_eq_false (by omega : ¬ |y|≤((18+d+s:Nat):Int)-(18+d:Nat)),ite_eq_left rfl,
       ite_eq_left (by omega : ((18+d+s:Nat):Int)-(19+(d-2):Nat)≤|y| ∧ |y|≤((18+d+s:Nat):Int)-19)]

private theorem separate (d : Nat) (large : 256≤d) (phase : 256∣d) :
    eval true d=response (core (18+d)) d (18+d) 0 ∧ eval false d= !(Rule30Submission.Joined.seam (d-2) (18+d)) := by
  rw [eval_spec,eval_spec,outer_strip _ (by omega),Rule30Submission.Joined.corner_strip _ _ large phase (by omega)]
  have same : selected true (18+d)=core (18+d) := by
    funext t x; simp [selected,core]
  rw [same]; exact ⟨rfl,rfl⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 2400000 in
theorem independent_controls :
    (response (core 530) 512 530 0=false ∧ Rule30Submission.Joined.seam 510 530=true) ∧
    (response (core 1298) 1280 1298 0=false ∧ Rule30Submission.Joined.seam 1278 1298=false) := by
  have a := separate 512 (by decide) (by decide)
  have b := separate 1280 (by decide) (by decide)
  have ea : eval true 512=false ∧ eval false 512=false := by decide +kernel
  have eb : eval true 1280=false ∧ eval false 1280=true := by decide +kernel
  constructor
  · refine ⟨a.1.symm.trans ea.1,?_⟩
    exact (by decide : ∀ v : Bool, (!v)=false → v=true) _ (a.2.symm.trans ea.2)
  · refine ⟨b.1.symm.trans eb.1,?_⟩
    exact (by decide : ∀ v : Bool, (!v)=true → v=false) _ (b.2.symm.trans eb.2)

end Rule30Submission.ControlCore
