import R037
import UniformFive
import Ruliology.CellularAutomata.Rule30InverseSpatialPeriod
import Mathlib.Dynamics.PeriodicPts.Defs

namespace Rule30Submission.VacuumTree
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30InverseSpatialPeriod
open Rule30Submission.ResetTail Function

abbrev Row := Int→Bool
def white : Row := fun _=>false
def black : Row := fun _=>true
def F (x : Row) := evol x 1

def G (x : Row) := Nonconstant x ∧ ∃ p : Nat,0<p ∧ p.Coprime 5 ∧ Period x p

private theorem haswhite {x : Row} (h : Nonconstant x) : ∃ j,x j=false := by
  obtain ⟨i,j,ne⟩:=h
  cases s : x i with
  | false => exact ⟨i,s⟩
  | true =>
    cases k : x j with
    | false => exact ⟨j,k⟩
    | true => exact False.elim (ne (s.trans k.symm))

theorem closed (x : Row) (h : G (F x)) : G x := by
  obtain ⟨nc,p,hp,cop,per⟩:=h
  exact ⟨nonconstant_before nc,2*p,by omega,Nat.Coprime.mul_left (by decide) cop,
    period_predecessor hp per (haswhite nc)⟩

theorem pairBound (x : Row) (h : G x) (a b c : Row)
    (p : F a=x) (q : F b=x) (r : F c=x) : a=b ∨ a=c ∨ b=c := by
  obtain ⟨nc,n,hn,_,per⟩:=h
  obtain ⟨j,wh⟩:=haswhite nc
  have hw : WhiteCofinal (F a) := p ▸ frequent_of_period hn per wh
  exact two_predecessors hw (p.trans q.symm) (p.trans r.symm)

private def shift (x : Row) (j : Int):=x (j+1)
private theorem powers (x : Row) (n : Nat) (j : Int) : (shift^[n] x) j=x (j+n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',shift,ih,show j+1+(n:Int)=j+((n+1:Nat):Int) by omega]

private theorem asPeriod (x : Row) (n : Nat) : Period x n ↔ IsPeriodicPt shift n x := by
  change (∀ j,x (j+n)=x j) ↔ shift^[n] x=x
  constructor
  · intro h; funext j; rw [powers,h]
  · intro h j; exact (powers x n j).symm.trans (congrFun h j)

private theorem gap {x : Row} (good : G x) : ∃ y : Int,x (y-5)≠x y := by
  obtain ⟨⟨a,b,ne⟩,p,_,cop,hp⟩:=good
  by_contra! all_
  have five : Period x 5 := by
    intro z; simpa using (all_ (z+5)).symm
  have one:=((asPeriod _ _).mp hp).gcd ((asPeriod _ _).mp five)
  rw [cop.gcd_eq_one] at one
  have single : Period x 1 := (asPeriod _ _).mpr one
  have same (i : Int) (j : Nat) : x (i+j)=x i := by
    induction j with
    | zero => simp
    | succ j ih => exact (show x (i+((j+1:Nat):Int))=x (i+j) by simpa only [Nat.cast_add,Nat.cast_one,Int.add_assoc] using single (i+j)).trans ih
  by_cases le : a≤b
  · exact ne (by simpa only [Int.toNat_of_nonneg (show 0≤b-a by omega),show a+(b-a)=b by omega] using (same a (b-a).toNat).symm)
  · exact ne (by simpa only [Int.toNat_of_nonneg (show 0≤a-b by omega),show b+(a-b)=a by omega] using same b (a-b).toNat)

theorem iterF (x : Row) (t : Nat) : F^[t] x=evol x t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',ih];rfl

theorem propagate_period {x : Row} {p : Nat} (h : Period x p) (t : Nat) :
    Period (evol x t) p := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro j
    rw [evol,evol,show j+(p:Int)-1=j-1+p by omega,show j+(p:Int)+1=j+1+p by omega,
      ih,ih,ih]

private theorem unique_by_reset {x : Row} (good : G x) {j : Int} {k : Nat}
    (at_ : Reset x j (3*k+1)) (v w : Row) (a : F v=x) (b : F w=x) : v=w := by
  obtain ⟨_,p,pos,_,per⟩:=good
  have rep (i : Int) (n : Nat) : x (i+(n*p:Nat))=x i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Nat.cast_add,←Int.add_assoc,per,ih]
  funext z
  by_contra diff
  let N:=(z-j).toNat+1
  let d:Int:=(N*p:Nat)
  have size : N≤N*p := Nat.le_mul_of_pos_right _ pos
  have east : z<j+d := by
    change z<j+((N*p:Nat):Int)
    have nn : z-j<(N:Int) := by dsimp [N]; omega
    omega
  have translated : Reset x (j+d) (3*k+1) := by
    obtain ⟨left,right,ones⟩:=at_
    refine ⟨(rep j N).trans left,?_,fun h lt=>?_⟩
    · rw [show j+d+((3*k+1:Nat):Int)+1=(j+((3*k+1:Nat):Int)+1)+d by omega]
      exact (rep _ N).trans right
    · rw [show j+d+(h:Int)+1=(j+h+1)+d by omega]
      exact (rep _ N).trans (ones h lt)
  have eqv : step v=x:=a
  have eqw : step w=x:=b
  exact barrier v w z (j+d) k (fun i _=>congrFun (eqv.trans eqw.symm) i) diff east (eqv ▸ translated)

/-- In every five backward choices feeding an eligible row, at least one
output has a unique possible full-line predecessor. -/
theorem forced_five (v : Row) (h : G (F^[5] v)) : ∃ j<5,∀ a b : Row,
    F a=F^[j+1] v → F b=F^[j+1] v → a=b := by
  have good4:=closed _ h
  have good3:=closed _ good4
  have good2:=closed _ good3
  have good1:=closed _ good2
  change G (F v) at good1
  obtain ⟨z,disc⟩:=gap good1
  let u:=evol (F v)
  obtain ⟨t,q,a,_,reset⟩:=UniformFive.west u (fun _ _=>rfl) 0 z disc
  have gt : G (F^[t.val+1] v) := by
    have lim:=t.isLt
    interval_cases it : t.val <;> first | exact good1 | exact good2 | exact good3 | exact good4 | exact h
  have eq : u (0+t.val)=F^[t.val+1] v := by simp only [Nat.zero_add,iterate_succ_apply,iterF,u]
  rw [eq] at reset
  exact ⟨t.val,t.isLt,unique_by_reset gt reset⟩

end Rule30Submission.VacuumTree
