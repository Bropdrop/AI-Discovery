import R019

namespace Rule30Submission.Ray
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Blocks Rule30Submission.Filter

def stepField (B : Nat) : Field := fun x => decide (x < -(B:Int))

-- Driven only by the actual quadratic value at the moving westernmost bond.
def edge (B : Nat) : Nat → Field
  | 0 => fun _ => false
  | t+1 => add (L (edge B t)) (fun x => point (B+t) x && Q (B+t) x)

private theorem live (a : Nat) : Q (a+1) (-((a+1:Nat):Int))=true := by
  simp only [Q,cell_left_edge,Bool.true_and]
  have e := D_one a
  unfold D at e
  convert e using 2; omega

private theorem linear (z y : Field) : L (add z y)=add (L z) (L y) := by
  funext x; simp [L,three,add,Bool.xor_left_comm,Bool.xor_comm]

private theorem ray_step (a : Nat) :
    add (L (stepField a)) (point a)=stepField (a+1) := by
  funext x
  by_cases p : x < -(a:Int)-1
  · simp [add,L,three,point,stepField,show x-1< -(a:Int) by omega,
      show x< -(a:Int) by omega,show x+1< -(a:Int) by omega,show x≠ -(a:Int) by omega]; omega
  by_cases h : x= -(a:Int)-1
  · subst x; simp [add,L,three,point,stepField]; omega
  by_cases h' : x= -(a:Int)
  · subst x; simp [add,L,three,point,stepField]
  · simp [add,L,three,point,stepField,show ¬x-1< -(a:Int) by omega,
      show ¬x< -(a:Int) by omega,show ¬x+1< -(a:Int) by omega,h']; omega

theorem exact_field (B t : Nat) (hb : 0<B) :
    edge B t = add (run (stepField B) t) (stepField (B+t)) := by
  induction t with
  | zero => funext x; simp [edge,add,run]
  | succ t ih =>
    have src : (fun x => point (B+t) x && Q (B+t) x) = point (B+t) := by
      funext x; by_cases h : x= -((B+t:Nat):Int)
      · subst x
        obtain ⟨a,ha⟩ : ∃ a,B+t=a+1 := ⟨B+t-1,by omega⟩
        rw [ha,live]; simp
      · simp only [point,decide_eq_false h,Bool.false_and]
    rw [edge,ih,linear,src,show B+(t+1)=B+t+1 by omega,←ray_step]
    funext x; simp [run,add]

private theorem outside (B t : Nat) (x : Int) :
    (x< -(B:Int)-t → run (stepField B) t x=true) ∧
    (-(B:Int)+t≤x → run (stepField B) t x=false) := by
  induction t generalizing x with
  | zero => simp [run,stepField]
  | succ t ih =>
    constructor
    · intro h; rw [run,L,(ih _).1 (by omega),(ih _).1 (by omega),(ih _).1 (by omega)]; rfl
    · intro h; rw [run,L,(ih _).2 (by omega),(ih _).2 (by omega),(ih _).2 (by omega)]; rfl

private theorem front (B t : Nat) :
    run (stepField B) t (-(B:Int)-t)=false ∧
    run (stepField B) t (-(B:Int)-t+1)=decide (t%2=1) := by
  induction t with
  | zero => simp [run,stepField]
  | succ t ih =>
    let f : Int := -(B:Int)-t
    have h₀ : run (stepField B) t f=false := ih.1
    have h₁ : run (stepField B) t (f+1)=decide (t%2=1) := ih.2
    rw [show -(B:Int)-(t+1:Nat)=f-1 by dsimp [f]; omega]
    simp only [run,L,sub_add_cancel,h₀,h₁,
      (outside B t (f-1-1)).1 (by dsimp [f]; omega),
      (outside B t (f-1)).1 (by dsimp [f]; omega)]
    simp [three]
    by_cases e : t%2=1
    · simp [e,show (t+1)%2≠1 by omega]
    · simp [e,show (t+1)%2=1 by omega]

def response (B : Nat) := startAt B (fun t => edge B t 0)

private theorem join (z : Field) (a b : Nat) : run z (a+b)=run (run z a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L ih

private theorem linear_run (z y : Field) (t : Nat) :
    run (add z y) t=add (run z t) (run y t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,linear]; rfl

private def packet (B q P : Nat) := sample q
  (add (run (stepField B) (q+1-B)) (run (stepField B) (q+1-P-B)))

private theorem pull (B k P n : Nat) (hb : 0<B) (fits : B+P≤2^k+1) :
    phase (2^k) P (response B) n=readout (packet B (2^k) P) n := by
  let q := 2^k
  have fit : B+P≤q+1 := fits
  change lag P (startAt B (fun t => edge B t 0)) ((n+1)*q+1-P)=_
  rw [Nat.succ_mul]
  simp only [lag,startAt,ite_eq_left (by omega : B≤n*q+q+1-P+P),
    ite_eq_left (by omega : B≤n*q+q+1-P),exact_field B _ hb,add,stepField,
    decide_eq_false (by omega : ¬(0:Int)< -((B+(n*q+q+1-P+P-B):Nat):Int)),
    decide_eq_false (by omega : ¬(0:Int)< -((B+(n*q+q+1-P-B):Nat):Int)),Bool.xor_false]
  unfold readout packet
  rw [decimation]
  simp only [sample,Int.mul_zero,linear_run,add,←join]
  dsimp [q] at *
  congr 2 <;> omega

private theorem away (B q P : Nat) (hb : 2≤B) (hq : 2≤q) (fit : B+P≤q+1)
    (x : Int) (h : x< -1 ∨ 0<x) : packet B q P x=false := by
  unfold packet sample add
  rcases h with h|h
  · have m := Int.mul_le_mul_of_nonneg_left (show x≤ -2 by omega) (show (0:Int)≤q by omega)
    rw [(outside B _ _).1 (by linarith only [m,show (q:Int)≥2 by omega,
      show ((q+1-B:Nat):Int)=(q:Int)+1-B by omega]),
      (outside B _ _).1 (by linarith only [m,show (q:Int)≥2 by omega,
      show ((q+1-P-B:Nat):Int)≤(q:Int)+1-B by omega])]; rfl
  · have m := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega) (show (0:Int)≤q by omega)
    have low : (q:Int)≤(q:Int)*x := by simpa using m
    rw [(outside B _ _).2 (by omega),(outside B _ _).2 (by omega)]; rfl

private theorem next_site (b q P : Nat) (evenQ : q%2=0) (hp : 0<P) (fit : 2*b+2+P≤q+1) :
    packet (2*b+2) q P (-1)=decide (P=1) := by
  let B := 2*b+2
  have h : B+P≤q+1 := fit
  let s := q+1-B
  let o := q+1-P-B
  have f := (front B s).2
  rw [show -(B:Int)-(s:Int)+1= -(q:Int) by dsimp [s]; omega,
      decide_eq_true (by dsimp [s,B]; omega : s%2=1)] at f
  change xor (run (stepField B) s ((q:Int)*(-1))) (run (stepField B) o ((q:Int)*(-1)))=_
  rw [Int.mul_neg_one,f]
  by_cases one : P=1
  · have e := (front B o).1
    rw [show -(B:Int)-(o:Int)= -(q:Int) by dsimp [o]; omega] at e
    rw [e,decide_eq_true one]; rfl
  · rw [(outside B o _).1 (by dsimp [o]; omega),decide_eq_false one]; rfl

theorem filtered_edge (b k P n : Nat) (hp : 0<P) (fit : 2*b+2+P≤2^k+1) :
    extract (2^k) P (response (2*b+2)) n=(decide (P=1) && lag 1 g n) := by
  let B := 2*b+2
  let q := 2^k
  have hq : 2≤q := by dsimp [q]; omega
  have evenQ : q%2=0 := by
    cases k with
    | zero => simp [q] at hq
    | succ k => simp [q,Nat.pow_succ]
  let z := packet B q P
  have far (x : Int) (h : x< -1 ∨ 0<x) : z x=false := away B q P (by dsimp [B]; omega) hq fit x h
  have west : z (-1)=decide (P=1) := next_site b q P evenQ hp fit
  change xor (phase q P (response B) (n+1)) (phase q P (response B) n)=_
  rw [pull B k P (n+1) (by dsimp [B]; omega) fit,pull B k P n (by dsimp [B]; omega) fit]
  change xor (readout z (n+1)) (readout z n)=_
  by_cases one : P=1
  · have outer : Outer z 1 := by
      refine ⟨?_,?_⟩
      · change xor (z (-1)) (z 1)=true
        rw [west,decide_eq_true one,far _ (by omega)]; rfl
      · intro j hj; rw [shell,far _ (by omega),far _ (by omega)]; rfl
    simp [one_shell z outer,one,lag,Bool.xor_left_comm,Bool.xor_comm]
  · have quiet (x : Int) (h : x≠0) : z x=false := by
      by_cases e : x= -1
      · rw [e,west,decide_eq_false one]
      · exact far _ (by omega)
    have sym : mirror z := by
      intro x; by_cases e : x=0
      · simp [e]
      · rw [quiet _ (by omega),quiet _ e]
    simp [readout,mirror_center z sym,one]

-- After deleting the moving edge, every other genuine emission is retained.
def rest (B t : Nat) := add (net B t) (edge B t)

theorem rest_step (B t : Nat) (x : Int) :
    rest B (t+1) x = xor (L (rest B t) x)
      (if x= -((B+t:Nat):Int) then false else Q (B+t) x) := by
  simp only [rest,net,edge,linear,add,point]
  by_cases e : x= -((B+t:Nat):Int)
  · simp only [decide_eq_true e,ite_eq_left e,Bool.true_and]
    simp [Bool.xor_left_comm,Bool.xor_comm]
  · simp only [decide_eq_false e,ite_eq_right e,Bool.false_and,Bool.xor_false]
    simp [Bool.xor_left_comm,Bool.xor_comm]

def remainder (B : Nat) := startAt B (fun t => rest B t 0)

theorem filtered_rest (b k P n : Nat) (hp : 1<P) (fit : 2*b+2+P≤2^k+1) :
    extract (2^k) P (remainder (2*b+2)) n=extract (2^k) P (future (2*b+2)) n := by
  let B := 2*b+2
  have split (t : Nat) : remainder B t=xor (future B t) (response B t) := by
    unfold remainder future response startAt
    split <;> simp [rest,add]
  have linearity : extract (2^k) P (remainder B) n =
      xor (extract (2^k) P (future B) n) (extract (2^k) P (response B) n) := by
    simp only [extract,lag,phase,split]
    exact (by decide : ∀ a b c d e f g h : Bool, xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) = xor (xor (xor a c) (xor e g)) (xor (xor b d) (xor f h))) _ _ _ _ _ _ _ _
  rw [linearity,filtered_edge b k P n (by omega) fit,decide_eq_false (by omega : P≠1)]
  simp [B]

private theorem solve_bit (b k P n : Nat) (pos : 0<P) (fit : 2*b+1+P≤2^k) :
    extract (2^k) P (future (2*b+2)) n =
      xor (extract (2^k) P center n) (lag 1 g n) := by
  rw [actual_filter b k P n pos fit]
  simp [Bool.xor_comm]

theorem equal_pairs :
    (extract 4 2 (future 2) 0=false ∧ extract 4 2 (future 2) 2=false) ∧
    (extract 4 3 (future 2) 0=true ∧ extract 4 3 (future 2) 2=true) := by
  change (extract (2^2) 2 (future (2*0+2)) 0=false ∧ extract (2^2) 2 (future (2*0+2)) 2=false) ∧
    (extract (2^2) 3 (future (2*0+2)) 0=true ∧ extract (2^2) 3 (future (2*0+2)) 2=true)
  rw [solve_bit 0 2 2 0 (by decide) (by decide),solve_bit 0 2 2 2 (by decide) (by decide),
      solve_bit 0 2 3 0 (by decide) (by decide),solve_bit 0 2 3 2 (by decide) (by decide)]
  decide +kernel

-- The leftmost possible arrival of the complete p-tick block for a single layer.
def layer (h A : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (layer h A n)) (fun x =>
      decide (x=(h:Int)-(A+n:Nat)) && Q (A+n) x)

private theorem layer_support (h A n : Nat) (x : Int)
    (lo : x < (h:Int)-A-n+1) : layer h A n x=false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [layer,add,L,three,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega),
      decide_eq_false (by omega : x≠(h:Int)-(A+n:Nat)),Bool.false_and,Bool.xor_false]

theorem beyond_clock (h B p : Nat) (deeper : p<h) :
    layer h (B+1) p (-(B:Int)) = false :=
  layer_support _ _ _ _ (by omega)

end Rule30Submission.Ray
