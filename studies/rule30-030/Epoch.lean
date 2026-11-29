import Active
import Ruliology.CellularAutomata.Rule30Prize

namespace Rule30Submission.Epoch
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale

/-- At a center terminal age C, these are the western samples at (C-p,-p). -/
def west (h : Int) (t : Nat) := cell t ((t:Int)-h)

private theorem next (h : Int) (t : Nat) :
    west (h+2) (t+1)=xor (west (h+2) t) (west (h+1) t || west h t) := by
  unfold west; rw [cell,rule]; push_cast
  rw [show (t:Int)+1-(h+2)-1=(t:Int)-(h+2) by ring,
      show (t:Int)+1-(h+2)=(t:Int)-(h+1) by ring,
      show (t:Int)-(h+1)+1=(t:Int)-h by ring]

private theorem force (h : Int) (t : Nat) (lit : west h t=true) :
    west (h+2) t≠west (h+2) (t+1) ∧ west (h+1) t≠west (h+1) (t+1) := by
  have a:=next h t
  have b:=next (h-1) t
  rw [show h-1+2=h+1 by ring,sub_add_cancel] at b
  rw [lit] at a b
  cases p : west (h+2) t <;> cases q : west (h+1) t <;> simp_all

/-- A black bit forces an actual transition on every farther western ray, with
    delay at most floor((distance-1)/2). No assumption about surrounding
    cells is needed: an OR containing black cannot cancel. -/
theorem black_forces_flip (h : Int) (n t : Nat) (lit : west h t=true) :
    ∃ s : Nat, 2*s≤n ∧ west (h+(n+1:Nat)) (t+s)≠west (h+(n+1:Nat)) (t+s+1) := by
  induction n using Nat.twoStepInduction generalizing h t with
  | zero => exact ⟨0,by omega,by simpa using (force h t lit).2⟩
  | one => exact ⟨0,by omega,by simpa using (force h t lit).1⟩
  | more n ih _ =>
    have change_ := (force h t lit).1
    have some_ : ∃ b : Nat, b≤1 ∧ west (h+2) (t+b)=true := by
      cases e : west (h+2) t with
      | true => exact ⟨0,by decide,by simpa using e⟩
      | false =>
        refine ⟨1,by decide,?_⟩
        cases f : west (h+2) (t+1) <;> simp_all
    obtain ⟨b,hb,wb⟩:=some_
    obtain ⟨s,hs,flip⟩:=ih (h+2) (t+b) wb
    refine ⟨b+s,by omega,?_⟩
    simpa only [Nat.add_assoc,show h+2+(n+1:Nat)=h+(n+2+1:Nat) by push_cast; ring] using flip

private theorem repeat_color (P T : Nat) (per : ∀t≥T,cell (t+P) 0=cell t 0)
    (A : Nat) (late : T≤A) (n : Nat) : cell (A+n*P) 0=cell A 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,per _ (by omega),ih]

private theorem black_window (P T : Nat) (pos : 0<P)
    (per : ∀t≥T,cell (t+P) 0=cell t 0) (A : Nat) (late : T≤A) :
    ∃ t, A≤t ∧ t<A+P ∧ cell t 0=true := by
  by_contra h
  apply Rule30Prize.no_column_eventually_constant 0
  refine ⟨A,false,fun t ht=>?_⟩
  let a:=(t-A)%P
  have ha : a<P:=Nat.mod_lt _ pos
  have wh : cell (A+a) 0=false := by
    cases e : cell (A+a) 0 with
    | false => rfl
    | true => exact False.elim (h ⟨A+a,by omega,by omega,e⟩)
  have split := Nat.mod_add_div (t-A) P
  have eqn : A+a+(t-A)/P*P=t := by dsimp [a]; rw [Nat.mul_comm _ P]; omega
  rw [←eqn,repeat_color _ _ per _ (by omega),wh]

/-- Under an eventual period, each radial band [p,3p] contains a western
    transition. Disjoint choices of p force distinct genuine transitions. -/
theorem band (C p P T : Nat) (pos : 0<P) (wide : P≤p) (late : T+3*p≤C)
    (per : ∀t≥T,cell (t+P) 0=cell t 0) :
    ∃ t, C-3*p≤t ∧ t<C-p ∧ west C t≠west C (t+1) := by
  obtain ⟨t,lt_,ht,bit⟩:=black_window P T pos per (C-3*p) (by omega)
  have seed : west t t=true := by simpa [west] using bit
  obtain ⟨s,hs,flip⟩:=black_forces_flip t (C-t-1) t seed
  have e : (t:Int)+(C-t-1+1:Nat)=C := by omega
  rw [e] at flip
  exact ⟨t+s,by omega,by omega,flip⟩

end Rule30Submission.Epoch
