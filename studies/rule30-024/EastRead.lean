import R023

namespace Rule30Submission.EastRead
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Filter Rule30Submission.Blocks Rule30Submission.Ray

private theorem front (b t : Nat) :
    (∀ x : Int, x < -(b:Int)-t → run (stepField b) t x=true) ∧
    (∀ x : Int, -(b:Int)+t ≤ x → run (stepField b) t x=false) ∧
    run (stepField b) t (-(b:Int)-t)=false := by
  induction t with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro x h; simp [run,stepField] at *; exact h
    · intro x h; simp [run,stepField] at *; omega
    · simp [run,stepField]
  | succ t ih =>
    refine ⟨?_,?_,?_⟩
    · intro x h
      rw [run,L,ih.1 _ (by omega),ih.1 _ (by omega),ih.1 _ (by omega)]; rfl
    · intro x h
      rw [run,L,ih.2.1 _ (by omega),ih.2.1 _ (by omega),ih.2.1 _ (by omega)]; rfl
    · rw [run,L,ih.1 _ (by omega),ih.1 _ (by omega),
        show -(b:Int)-((t+1:Nat):Int)+1= -(b:Int)-t by omega,ih.2.2]
      rfl

private theorem join (z : Field) (a b : Nat) : run z (a+b)=run (run z a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L ih

private theorem distribute (z y : Field) (t : Nat) :
    run (add z y) t=add (run z t) (run y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]; funext x; simp [L,run,add,three,Bool.xor_left_comm,Bool.xor_comm]

theorem read_signature (f : Nat → Bool) (b k P n : Nat) (hb : 0<b) (hp : 0<P)
    (fit : b+P≤2^k) (trace : ∀ m, f (2*b+1+2*m)=edge b m 0) :
    extract (2*(2^k)) (2*P) f n = lag 1 g n := by
  let q := 2^k
  let s := q-b
  let o := q-b-P
  let z := sample q (add (run (stepField b) s) (run (stepField b) o))
  have fits : b+P≤q := fit
  have qs : (s:Int)+b=q := by dsimp [s]; omega
  have qo : (o:Int)+b+P=q := by dsimp [o]; omega
  have phase_read (j : Nat) : phase (2*q) (2*P) f j=readout z j := by
    have at_late : (j+1)*(2*q)+1-2*P+2*P=2*b+1+2*(s+j*q) := by
      rw [show (j+1)*(2*q)=2*(j*q)+2*q by ring]; dsimp [s]; omega
    have at_early : (j+1)*(2*q)+1-2*P=2*b+1+2*(o+j*q) := by
      rw [show (j+1)*(2*q)=2*(j*q)+2*q by ring]; dsimp [o]; omega
    rw [phase,lag,at_late,at_early]
    simp only [trace,exact_field b _ hb,add,stepField,
      decide_eq_false (by omega : ¬(0:Int)< -((b+(s+j*q):Nat):Int)),
      decide_eq_false (by omega : ¬(0:Int)< -((b+(o+j*q):Nat):Int)),Bool.xor_false]
    unfold readout z
    rw [decimation]
    simp only [sample,Int.mul_zero,distribute,add,←join]
    rfl
  have qpos : 0 < (q:Int) := by omega
  have right (x : Int) (pos : 0<x) : z x=false := by
    have m := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega) (show (0:Int)≤q by omega)
    have h : (q:Int) ≤ (q:Int)*x := by simpa using m
    change xor (run _ s _) (run _ o _)=false
    rw [(front b s).2.1 _ (by omega),(front b o).2.1 _ (by omega)]; rfl
  have left (x : Int) (neg : x < -1) : z x=false := by
    have m := Int.mul_le_mul_of_nonneg_left (show x≤ -2 by omega) (show (0:Int)≤q by omega)
    change xor (run _ s _) (run _ o _)=false
    rw [(front b s).1 _ (by linarith),(front b o).1 _ (by linarith)]; rfl
  have west : z (-1)=true := by
    change xor (run _ s ((q:Int)*(-1))) (run _ o ((q:Int)*(-1)))=true
    rw [Int.mul_neg_one,show -(q:Int)= -(b:Int)-s by omega,(front b s).2.2,
      (front b o).1 _ (by omega)]
    rfl
  have outer : Outer z 1 := by
    constructor
    · change xor (z (-1)) (z 1)=true
      rw [west,right 1 (by decide)]; rfl
    · intro j hj; rw [shell,left _ (by omega),right _ (by omega)]; rfl
  change xor (phase (2*q) (2*P) f (n+1)) (phase (2*q) (2*P) f n)=_
  simp only [phase_read,one_shell z outer,lag]
  simp [Bool.xor_left_comm,Bool.xor_comm]

end Rule30Submission.EastRead
