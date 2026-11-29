import R030
import Ruliology.CellularAutomata.Rule30LeftUnbounded

namespace Rule30Submission.AncestralFront
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory

def delta (P t : Nat) (x : Int) := xor (Q (t+P) x) (Q t x)

/-- A black cell persisting on a left-moving diagonal complements the
    actual emission at its western bond between the two successive ages. -/
theorem toggle (a : Nat) (x : Int) (right : cell a (x+1)=true)
    (arrive : cell (a+1) x=true) : xor (Q a x) (Q (a+1) x)=true := by
  simp only [Q,right,arrive,Bool.and_true,Bool.true_and]
  rw [cell_succ' a (x+1) x (x+1) (x+1+1) (by omega) rfl rfl,right]
  cases cell a x <;> rfl

private theorem pack (N : Nat) :
    ∃ H T : Nat, ∃ S : Finset Nat, S.card=N ∧
      ∀ h∈S, h≤H ∧ ∀ a≥T,D h a=true := by
  induction N with
  | zero => exact ⟨0,0,∅,rfl,by simp⟩
  | succ N ih =>
    obtain ⟨H,T,S,count,full⟩:=ih
    obtain ⟨j,large,U,black⟩:=Rule30LeftUnbounded.D_infinitely_many_black H
    have fresh : j∉S := fun mem=>by have h:=(full j mem).1; omega
    refine ⟨j,max T U,insert j S,by rw [Finset.card_insert_of_notMem fresh,count],?_⟩
    intro h mem
    rcases Finset.mem_insert.mp mem with same|old
    · subst h; exact ⟨le_rfl,fun a ht=>black a (by omega)⟩
    · exact ⟨(full h old).1.trans (by omega),fun a ht=>(full h old).2 a (by omega)⟩

/-- N distinct fixed depths give N simultaneous two-age parity witnesses.
    The same depths and onset work for *every* larger lag and *every* later
    start. Each older bond is outside the older singleton at both ages. -/
theorem persistent (N : Nat) :
    ∃ H T : Nat, ∃ S : Finset Nat, S.card=N ∧ ∀ h∈S, h≤H ∧
      ∀ P>H, ∀ t≥T, let x:=(h:Int)-1-(t+P:Nat)
        x< -((t+1:Nat):Int) ∧ xor (delta P t x) (delta P (t+1) x)=true := by
  obtain ⟨H,T,S,count,full⟩:=pack N
  refine ⟨H,T,S,count,?_⟩
  intro h mem
  obtain ⟨cap,black⟩:=full h mem
  refine ⟨cap,?_⟩
  intro P lag t late
  let x : Int := h-1-(t+P:Nat)
  have outside : x< -((t+1:Nat):Int) := by dsimp [x]; omega
  have first : Q t x=false := by rw [Q,cell_eq_false_of_lt _ _ (by omega),Bool.false_and]
  have second : Q (t+1) x=false := by rw [Q,cell_eq_false_of_lt _ _ outside,Bool.false_and]
  have into : cell (t+P+1) x=true := by
    have h':=black (t+P+1) (by omega)
    change cell (t+P+1) ((h:Int)-(t+P+1:Nat))=true at h'
    exact (cell_congr (by dsimp [x]; omega)).trans h'
  have from_ : cell (t+P) (x+1)=true := by
    have h':=black (t+P) (by omega)
    change cell (t+P) ((h:Int)-(t+P:Nat))=true at h'
    exact (cell_congr (by dsimp [x]; omega)).trans h'
  refine ⟨outside,?_⟩
  change xor (delta P t x) (delta P (t+1) x)=true
  simp only [delta,first,second,Bool.xor_false,show t+1+P=t+P+1 by omega]
  exact toggle _ _ from_ into

/-- The intervals can be placed after any proposed transient and the lag can
    be chosen divisible by any proposed period. The N witnesses are distinct
    physical sites, each emitting a true difference at precisely one tick. -/
theorem qualified (N L onset : Nat) (pos : 0<L) :
    ∃ P T : Nat, 0<P ∧ L∣P ∧ onset≤T ∧ ∀ t≥T, ∃ sites : Finset Int,
      sites.card=N ∧ ∀ x∈sites,x< -((t+1:Nat):Int) ∧
        xor (delta P t x) (delta P (t+1) x)=true := by
  obtain ⟨H,T,S,size,full⟩:=persistent N
  let P:=L*(H+1)
  have big : H<P := by
    have lower:=(Nat.le_mul_of_pos_left (H+1) pos)
    dsimp [P]; omega
  refine ⟨P,max T onset,by omega,⟨H+1,rfl⟩,by omega,?_⟩
  intro t late
  let loc (h : Nat):=(h:Int)-1-(t+P:Nat)
  have inj : Function.Injective loc := by intro a b eqn; dsimp [loc] at eqn; omega
  refine ⟨S.image loc,(Finset.card_image_of_injective _ inj).trans size,?_⟩
  intro x mem
  obtain ⟨h,hs,rfl⟩:=Finset.mem_image.mp mem
  exact (full h hs).2 P big t (by omega)

end Rule30Submission.AncestralFront
