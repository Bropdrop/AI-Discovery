import Diamond
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.Controls
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Diamond Rule30Submission.PeriodEcho

-- Reset the driven field to white at age A and inject only the actual quadratic products.
private theorem response (d A s : Nat) (x : Int) :
    echo d (fun j => net A j x) s =
      xor (xor (net A s (x-d)) (net A s (x+d))) (bonds d (A+s) x) := by
  induction d using Nat.twoStepInduction generalizing s with
  | zero => simp [echo,bonds]
  | one =>
    simp [echo,bonds,net,add,L,three,Bool.xor_comm,Bool.xor_left_comm]
  | more n ih jh =>
    rw [echo,jh,jh,ih,bonds,show A+(s+1)=A+s+1 by omega]
    simp only [net,add,L,three,
      show x-(n+1:Nat)-1=x-(n+2:Nat) by omega,
      show x-(n+1:Nat)+1=x-n by omega,
      show x+(n+1:Nat)-1=x+n by omega,
      show x+(n+1:Nat)+1=x+(n+2:Nat) by omega]
    -- The two inner pairs of spatial neighbors each occur twice.
    exact (by decide : ∀ a b c d e f p q y z h : Bool,
      xor (xor (xor (xor (xor (xor a (xor b c)) p) (xor (xor d (xor e f)) q)) y)
             (xor (xor b e) z)) (xor (xor c d) h) =
      xor (xor a f) (xor (xor (xor y z) h) (xor p q))) _ _ _ _ _ _ _ _ _ _ _

private def packed (K A : Nat) : Nat → Nat × Nat
  | 0 => (Rule30Window.row K A,0)
  | n+1 =>
    let (r,z) := packed K A n
    (Rule30Window.stepRow r, (z <<< 1) ^^^ (z ^^^ (z >>> 1)) ^^^ (r &&& (r >>> 1)))

private theorem raw (K A n : Nat) : (packed K A n).1=Rule30Window.row K (A+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Rule30Window.stepRow (packed K A n).1=_
    rw [ih]; rfl

private theorem kernel_bit (K A n i : Nat) (room : A+n≤K) (safe : n≤ i) :
    (packed K A n).2.testBit i= net A n ((i:Int)-K) := by
  induction n generalizing i with
  | zero => simp [packed,net]
  | succ n ih =>
    change (((packed K A n).2 <<< 1) ^^^ ((packed K A n).2 ^^^ ((packed K A n).2 >>> 1)) ^^^
      ((packed K A n).1 &&& ((packed K A n).1 >>> 1))).testBit i=_
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      decide_eq_true (by omega : 1≤ i), Bool.true_and,raw,Rule30Window.row_testBit K (A+n) (by omega),
      ih _ (by omega) (by omega : n≤ i-1),ih _ (by omega) (by omega : n≤ i),
      ih _ (by omega) (by omega : n≤1+i), net,add,L,three,Q,
      show ((i-1:Nat):Int)-K=(i:Int)-K-1 by omega,
      show ((1+i:Nat):Int)-K=(i:Int)-K+1 by omega]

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

private def evaluate (d : Nat) : Bool :=
  let A := 18+d
  let K := A+d
  dot (coeff d).1 (fun i => (packed K A i).2.testBit K) 0 (d+1)

private theorem evaluate_spec (d : Nat) : evaluate d=bonds d (18+d) 0 := by
  let A := 18+d
  let K := A+d
  have eqn := response d A 0 0
  simp only [net,Bool.xor_false,Bool.false_xor,Nat.add_zero] at eqn
  rw [echo_dot] at eqn
  unfold evaluate
  rw [←eqn]
  apply dot_match
  intro i hi
  simpa only [Int.sub_self] using kernel_bit K A i K (by dsimp [K]; omega) (by dsimp [K]; omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem actual_512 : bonds 512 (18+512) 0=false := by
  rw [←evaluate_spec 512]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem actual_1280 : bonds 1280 (18+1280) 0=true := by
  rw [←evaluate_spec 1280]
  decide +kernel

end Rule30Submission.Controls
