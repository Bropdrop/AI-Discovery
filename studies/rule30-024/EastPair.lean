import East
import EastRead

namespace Rule30Submission.EastPair
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.Filter Rule30Submission.Ray Rule30Submission.Blocks

def second (t : Nat) : Field := fun x => decide (x=(t:Int)-2) && Q t x
def source (t : Nat) := add (East.source t) (second t)
def field (B : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (field B n)) (source (B+n))
def tracePair (B : Nat) := startAt B (fun m => field B m 0)

theorem firing_two (t : Nat) : Q t ((t:Int)-2)=(t%2 == 1) := by
  change (R 2 t && cell t ((t:Int)-2+1))=_
  rw [show (t:Int)-2+1=(t:Int)-1 by omega,←show R 1 t=cell t ((t:Int)-1) by rfl,
    R_two_eq_one,R_one_eq]
  simp

private theorem src (t : Nat) (x : Int) : source t x =
    xor (decide (x=(t:Int)-1) && (t%2==1)) (decide (x=(t:Int)-2) && (t%2==1)) := by
  simp only [source,East.source,second,add]
  by_cases e : x=(t:Int)-1
  · rw [decide_eq_true e,decide_eq_false (by omega : x≠(t:Int)-2),e,East.firing]
  · rw [decide_eq_false e]
    by_cases d : x=(t:Int)-2
    · rw [decide_eq_true d,d,firing_two]
    · rw [decide_eq_false d]; rfl

private theorem even_src (v : Nat) (x : Int) : source (2*v) x=false := by
  simp [src]

private theorem odd_src (v : Nat) (x : Int) :
    source (2*v+1) x=xor (decide (x=2*(v:Int))) (decide (x=2*(v:Int)-1)) := by
  rw [src,show ((2*v+1:Nat):Int)-1=2*(v:Int) by omega,
    show ((2*v+1:Nat):Int)-2=2*(v:Int)-1 by omega]
  simp

private theorem step_src (v : Nat) (x : Int) :
    L (source (2*v+1)) (-2*x) = decide (x=1-(v:Int)) := by
  simp only [L,three,odd_src,decide_eq_false (by omega : -2*x-1≠2*(v:Int)),
    decide_eq_false (by omega : -2*x≠2*(v:Int)-1),
    decide_eq_false (by omega : -2*x+1≠2*(v:Int)),
    Bool.xor_false,Bool.false_xor]
  simp only [show (-2*x-1=2*(v:Int)-1) ↔ -2*x=2*(v:Int) by omega,
    show (-2*x+1=2*(v:Int)-1) ↔ x=1-(v:Int) by omega]
  simp

private theorem linear (z y : Field) : L (add z y)=add (L z) (L y) := by
  funext x; simp [L,three,add,Bool.xor_left_comm,Bool.xor_comm]

private theorem two (z : Field) (x : Int) :
    L (L z) (-2*x) = three (z (-2*(x-1))) (z (-2*x)) (z (-2*(x+1))) := by
  have eqn := congrFun (decimation z 1 1) (-x)
  change three (z (2*(-x-1))) (z (2*(-x))) (z (2*(-x+1)))=L (L z) (2*(-x)) at eqn
  rw [show -2*x=2*(-x) by omega,←eqn,
      show 2*(-x-1)= -2*(x+1) by omega,show 2*(-x+1)= -2*(x-1) by omega]
  simp [three,Bool.xor_left_comm,Bool.xor_comm]

private theorem west_live (m : Nat) (hm : 0<m) : Q m (-(m:Int))=true := by
  obtain ⟨a,rfl⟩ : ∃ a,m=a+1 := ⟨m-1,by omega⟩
  simp only [Q,cell_left_edge,Bool.true_and]
  have e := D_one a
  unfold D at e
  convert e using 2; omega

theorem coarse (b m : Nat) (hb : 0<b) (x : Int) :
    field (2*(b+1)) (2*m+1) (-2*x)=edge b m x := by
  induction m generalizing x with
  | zero =>
    change add (L (fun _ => false)) (source (2*(b+1)+0)) (-2*x) = false
    rw [Nat.add_zero,add,even_src]; rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,field,field]
    simp only [add,linear,two,show 2*(b+1)+(2*m+1+1)=2*(b+m+2) by omega,even_src,Bool.xor_false]
    rw [show 2*(b+1)+(2*m+1)=2*(b+m+1)+1 by omega,step_src,ih,ih,ih,edge,add,L,point]
    rw [show 1-((b+m+1:Nat):Int)= -((b+m:Nat):Int) by omega]
    by_cases h : x= -((b+m:Nat):Int)
    · rw [decide_eq_true h,h,west_live _ (by omega)]; rfl
    · rw [decide_eq_false h]; rfl

private theorem central (b m : Nat) (hb : 0<b) :
    tracePair (2*(b+1)) (2*(b+1)+1+2*m)=edge b m 0 := by
  simp only [tracePair,startAt,ite_eq_left (by omega : 2*(b+1)≤2*(b+1)+1+2*m),
    show 2*(b+1)+1+2*m-2*(b+1)=2*m+1 by omega]
  exact coarse b m hb 0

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

theorem filtered_pair (b k P n : Nat) (hb : 0<b) (hp : 0<P) (fit : b+1+P≤2^k) :
    extract (2*(2^k)) (2*P) (tracePair (2*(b+1))) n=false := by
  let q := 2^k
  let s := q-b-1
  let o := q-b-1-P
  let z := sample q (add (run (stepField b) s) (run (stepField b) o))
  have fits : b+1+P≤q := fit
  have qs : (s:Int)+b+1=q := by dsimp [s]; omega
  have qo : (o:Int)+b+1+P=q := by dsimp [o]; omega
  have phase_read (j : Nat) : phase (2*q) (2*P) (tracePair (2*(b+1))) j=readout z j := by
    have at_late : (j+1)*(2*q)+1-2*P+2*P=2*(b+1)+1+2*(s+j*q) := by
      rw [show (j+1)*(2*q)=2*(j*q)+2*q by ring]; dsimp [s]; omega
    have at_early : (j+1)*(2*q)+1-2*P=2*(b+1)+1+2*(o+j*q) := by
      rw [show (j+1)*(2*q)=2*(j*q)+2*q by ring]; dsimp [o]; omega
    rw [phase,lag,at_late,at_early]
    simp only [central b _ hb,exact_field b _ hb,add,stepField,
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
  have left (x : Int) (neg : x<0) : z x=false := by
    have m := Int.mul_le_mul_of_nonneg_left (show x≤ -1 by omega) (show (0:Int)≤q by omega)
    change xor (run _ s _) (run _ o _)=false
    rw [(front b s).1 _ (by linarith),(front b o).1 _ (by linarith)]; rfl
  have sym : mirror z := by
    intro x
    rcases lt_trichotomy x 0 with h|h|h
    · rw [left _ h,right _ (by omega)]
    · subst x; rfl
    · rw [right _ h,left _ (by omega)]
  change xor (phase (2*q) (2*P) (tracePair (2*(b+1))) (n+1))
    (phase (2*q) (2*P) (tracePair (2*(b+1))) n)=false
  simp only [phase_read,readout,mirror_center z sym,Bool.xor_self]

end Rule30Submission.EastPair
