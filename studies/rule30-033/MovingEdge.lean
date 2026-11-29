import FiniteHorizon
import Ruliology.CellularAutomata.Rule30FiniteConfigs

namespace Rule30Submission.MovingEdge
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteConfigs
open Rule30Submission ReservoirCount CounterLift FiniteHorizon

def start (L : Int) (b : Bool) (x : Int) :=
  decide (x=L) || decide (x=L+1) || (b && decide (x=L+3))

theorem support (L : Int) (b : Bool) :
    let r:=if b then L+3 else L+1
    start L b L=true ∧ start L b r=true ∧ ∀ x,x<L ∨ r<x → start L b x=false := by
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> refine ⟨by simp [start],by simp [start],?_⟩
  all_goals intro x out; simp [start,show x≠L by omega,show x≠L+1 by omega]
  exact fun h=>by omega

private theorem west (L : Int) (b : Bool) (t : Nat) (x : Int) (lt : x<L-t) :
    evol (start L b) t x=false :=
  evol_eq_false_of_lt (fun _ l=>(support L b).2.2 _ (Or.inl l)) t x lt

private def toggle (b : Bool) : Nat→Bool
  | 0 => b
  | n+1 => !toggle b n

private theorem unequal (h : Nat) : toggle false h ≠ toggle true h := by
  induction h with
  | zero => decide
  | succ h ih =>
    cases a : toggle false h <;> cases b : toggle true h <;> simp_all [toggle]

private theorem edge (L : Int) (b : Bool) (t : Nat) :
    let f:=evol (start L b) t
    let y:=L-(t:Int)
    f y=true ∧ f (y+1)=true ∧ f (y+2)=false ∧ f (y+3)=toggle b t := by
  induction t with
  | zero =>
    dsimp only [evol,Int.natCast_zero,Int.sub_zero,toggle]
    simp [start,show L+2≠L by omega,show L+2≠L+1 by omega,
      show L+2≠L+3 by omega,show L+3≠L by omega,show L+3≠L+1 by omega]
  | succ t ih =>
    let f:=evol (start L b) t
    let y:=L-(t:Int)
    obtain ⟨a,c,d,e⟩:=ih
    change f y=true at a
    change f (y+1)=true at c
    change f (y+2)=false at d
    change f (y+3)=_ at e
    have off : f (y-1)=false:=west L b t _ (by dsimp [y]; omega)
    have off2 : f (y-2)=false:=west L b t _ (by dsimp [y]; omega)
    have xy : L-((t+1:Nat):Int)=y-1 := by dsimp [y]; omega
    dsimp only
    rw [xy]
    simp only [evol]
    change rule (f (y-1-1)) (f (y-1)) (f (y-1+1))=_ ∧
      rule (f (y-1+1-1)) (f (y-1+1)) (f (y-1+1+1))=_ ∧
      rule (f (y-1+2-1)) (f (y-1+2)) (f (y-1+2+1))=_ ∧
      rule (f (y-1+3-1)) (f (y-1+3)) (f (y-1+3+1))=_
    simp only [show y-1-1=y-2 by omega,show y-1+1=y by omega,
      show y-1+2=y+1 by omega,show y-1+3=y+2 by omega,show y+1-1=y by omega,
      show y+1+1=y+2 by omega,show y+2-1=y+1 by omega,show y+2+1=y+3 by omega,
      off,off2,a,c,d,e,rule,toggle]
    cases toggle b t <;> decide

/-- At any fixed horizon these two finite seeds realize the same constant
    white center and two different terminal words sharing a black-containing
    prefix. The left edge arrives at site 2P-1. -/
theorem finite (P H : Nat) (pos : 0<P) :
    let L : Int := H+2*(P:Int)-1
    let u:=eastWord (4*P) H (start L false)
    let v:=eastWord (4*P) H (start L true)
    (∀ t≤H,∀ b:Bool,evol (start L b) t 0=false) ∧ (u,v)∈PairTree.candidates P := by
  let L : Int := H+2*(P:Int)-1
  let s : Int := 2*(P:Int)-1
  let out (b : Bool):=eastWord (4*P) H (start L b)
  have equ : L-H=s := by dsimp [s,L]; omega
  have front (b : Bool) := edge L b H
  dsimp only at front
  simp only [equ] at front
  have first (b : Bool) (i : Fin (4*P)) (e : ((i.val+1:Nat):Int)=s) : out b i=true := by
    change evol (start L b) H ((i.val+1:Nat):Int)=true
    rw [e]; exact (front b).1
  have second (b : Bool) (i : Fin (4*P)) (e : ((i.val+1:Nat):Int)=s+1) : out b i=true := by
    change evol (start L b) H ((i.val+1:Nat):Int)=true
    rw [e]; exact (front b).2.1
  have fourth (b : Bool) : out b ⟨2*P+1,by omega⟩=toggle b H := by
    change evol (start L b) H ((2*P+1+1:Nat):Int)=_
    rw [show ((2*P+1+1:Nat):Int)=s+3 by dsimp [s]; omega]
    exact (front b).2.2.2
  have different : out false≠out true := by
    intro same
    exact unequal H ((fourth false).symm.trans ((congrFun same ⟨2*P+1,by omega⟩).trans (fourth true)))
  have common : shorten (by omega : 2*P≤4*P) (out false)=shorten (by omega) (out true) := by
    funext j
    let i : Fin (4*P):=⟨j.val,by have := j.isLt; omega⟩
    change out false i=out true i
    by_cases before : ((i.val+1:Nat):Int)<s
    · exact (west L false H _ (by omega)).trans (west L true H _ (by omega)).symm
    rcases (show ((i.val+1:Nat):Int)=s ∨ ((i.val+1:Nat):Int)=s+1 by
      dsimp [i,s] at *; have := j.isLt; omega) with eq|eq
    · exact (first false i eq).trans (first true i eq).symm
    · exact (second false i eq).trans (second true i eq).symm
  have mark : RichImage.popMark (4*P) (2*P) 0 (out false) := by
    refine ⟨{2*P},by simp,?_⟩
    intro j mem
    obtain rfl:=Finset.mem_singleton.mp mem
    refine ⟨by omega,le_refl _,?_⟩
    change (if yes : 0<2*P ∧ 2*P≤4*P then out false ⟨2*P-1,by omega⟩ else false)=true
    rw [dite_eq_left (by omega)]
    exact second false _ (by dsimp [s]; omega)
  exact ⟨fun t before b=>west L b t _ (by dsimp [L]; omega),
    (PairTree.mem_candidates P (out false) (out true)).mpr ⟨different,common,mark⟩⟩

private theorem restrict (P K h H : Nat) (pos : 0<P) (w : Word K) (le : h≤H)
    (full : Coupled.Accepts pos H (fun _=>false) w) :
    Coupled.Accepts pos h (fun _=>false) w := by
  obtain ⟨f,center,word⟩:=(Coupled.accepts_iff ..).mp full
  refine (Coupled.accepts_iff ..).mpr ⟨evol f (H-h),?_,?_⟩
  · intro t
    rw [←CounterLift.shift]
    exact center ⟨H-h+t.val,by have := t.isLt; omega⟩
  · intro j
    rw [←CounterLift.shift,show H-h+h=H by omega]
    exact word j

/-- For each P, one and the same ordered candidate survives every observation
    horizon at the white P-clock. The finite realizing seeds may vary. -/
theorem forever (P : Nat) (pos : 0<P) :
    ∃ uv∈PairTree.candidates P, ∀ H,
      Coupled.Accepts pos H (fun _=>false) uv.1 ∧ Coupled.Accepts pos H (fun _=>false) uv.2 := by
  classical
  let out (H : Nat) (b : Bool) := eastWord (4*P) H (start ((H:Int)+2*(P:Int)-1) b)
  let uv (H : Nat) := (out H false,out H true)
  have cofinal : ∃ a,∀ B,∃ H≥B,uv H=a := by
    by_contra! miss
    choose cut away using miss
    let n:=Finset.univ.sup cut
    exact away (uv n) n (Finset.le_sup (f:=cut) (Finset.mem_univ _)) rfl
  obtain ⟨a,many⟩:=cofinal
  obtain ⟨N,_,eqN⟩:=many 0
  refine ⟨a,eqN ▸ (finite P N pos).2,?_⟩
  intro H
  obtain ⟨n,late,e⟩:=many H
  have accepted (b : Bool) : Coupled.Accepts pos n (fun _=>false) (out n b) :=
    (Coupled.accepts_iff ..).mpr ⟨_,fun t=>(finite P n pos).1 t.val (by have := t.isLt; omega) b,fun _=>rfl⟩
  rw [←e]
  exact ⟨restrict P _ H n pos _ late (accepted false),restrict P _ H n pos _ late (accepted true)⟩

end Rule30Submission.MovingEdge
