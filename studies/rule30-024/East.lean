import R023
namespace Rule30Submission.East
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.Ray Rule30Submission.Filter

-- Genuine quadratic emissions at the first bond inside the eastern edge.
def source (a : Nat) : Field := fun x => decide (x=(a:Int)-1) && Q a x
def field (B : Nat) : Nat → Field
  | 0 => fun _ => false
  | n+1 => add (L (field B n)) (source (B+n))
def eastTrace (B : Nat) := startAt B (fun n => field B n 0)

theorem firing (a : Nat) : Q a ((a:Int)-1) = (a%2 == 1) := by
  rw [Q,sub_add_cancel,show cell a (a:Int)=true from R_zero a,Bool.and_true]
  exact R_one_eq a

private theorem even_source (v : Nat) (x : Int) : source (2*v) x = false := by
  by_cases h : x=((2*v:Nat):Int)-1
  · rw [source,decide_eq_true h,h,firing]; simp
  · simp only [source,decide_eq_false h,Bool.false_and]

private theorem odd_source (v : Nat) (x : Int) :
    source (2*v+1) x=decide (x=2*(v:Int)) := by
  by_cases h : x= ((2*v+1:Nat):Int)-1
  · rw [source,decide_eq_true h,h,firing]; simp
  · simp only [source,decide_eq_false h,Bool.false_and,decide_eq_false (by omega : x≠2*(v:Int))]

private theorem lin (z y : Field) : L (add z y)=add (L z) (L y) := by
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
    field (2*b) (2*m+1) (-2*x)=edge b m x := by
  induction m generalizing x with
  | zero =>
    change add (L (fun _ => false)) (source (2*b+0)) (-2*x) = false
    rw [Nat.add_zero,add,even_source]; rfl
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,field,field]
    simp only [add,lin,two,show 2*b+(2*m+1+1)=2*(b+m+1) by omega,even_source,Bool.xor_false]
    rw [show 2*b+(2*m+1)=2*(b+m)+1 by omega]
    have src : L (source (2*(b+m)+1)) (-2*x) = decide (x= -((b+m:Nat):Int)) := by
      simp only [L,three,odd_source,decide_eq_false (by omega : -2*x-1≠2*((b+m:Nat):Int)),
        decide_eq_false (by omega : -2*x+1≠2*((b+m:Nat):Int)),Bool.false_xor,Bool.xor_false]
      congr 1; exact propext (by constructor <;> intro h <;> omega)
    rw [src,ih,ih,ih,edge,add,L,point]
    by_cases h : x= -((b+m:Nat):Int)
    · rw [decide_eq_true h,h,west_live _ (by omega)]; rfl
    · rw [decide_eq_false h]; rfl

theorem coarse_trace (b m : Nat) (hb : 0<b) :
    eastTrace (2*b) (2*b+1+2*m)=edge b m 0 := by
  simp only [eastTrace,startAt,ite_eq_left (by omega : 2*b≤2*b+1+2*m),
    show 2*b+1+2*m-2*b=2*m+1 by omega]
  exact coarse b m hb 0

end Rule30Submission.East
