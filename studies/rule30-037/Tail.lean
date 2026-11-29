import Poly

namespace Rule30Submission.EastTail
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EastOp Rule30Submission.Preload

abbrev World := Nat→Int→Bool
abbrev Local := Bool→Bool→Bool→Bool

def LeftPerm (f : Local) := ∀ l z a b, f l a b=f z a b → l=z
def Evolves (f : Local) (u : World) := ∀ t x,u (t+1) x=f (u t (x-1)) (u t x) (u t (x+1))
def Edge (u : World) := ∀ t : Nat,u t (-(t:Int))=true ∧ ∀ x : Int,x< -(t:Int) → u t x=false
def norm (u : World) (j t : Nat) := u (t+j) (j:Int)
def Agrees (a b : Stream) := ∃ T : Nat,∀t≥T,a t=b t

/-- Any eventual spacetime translation on adjacent columns must move at
the same velocity as the westernmost occupied site. Even the permitted
velocity is only a necessary condition. -/
theorem velocity (f : Local) (lp : LeftPerm f) (u : World) (dyn : Evolves f u) (edge : Edge u)
    (T H : Nat) (D q : Int)
    (a : ∀t≥T,u (t+H) (q+D)=u t q)
    (b : ∀t≥T,u (t+H) (q+1+D)=u t (q+1)) : (H:Int)+D=0 := by
  let Matches (x : Int):=∀t≥T,u (t+H) (x+D)=u t x
  have left (x : Int) (one:Matches x) (two:Matches (x+1)) : Matches (x-1) := by
    intro t late
    have up:=one (t+1) (by omega)
    rw [show t+1+H=t+H+1 by omega,dyn,dyn,one _ late,show x+D+1=x+1+D by omega,two _ late] at up
    simpa only [show x-1+D=x+D-1 by omega] using lp _ _ _ _ up
  have past (s : Nat) : Matches (q-s) ∧ Matches (q-s+1) := by
    induction s with
    | zero => simpa using And.intro a b
    | succ s ih =>
      exact ⟨by simpa only [show q-((s+1:Nat):Int)=q-s-1 by omega] using left _ ih.1 ih.2,
        by simpa only [show q-((s+1:Nat):Int)+1=q-s by omega] using ih.1⟩
  have west (x : Int) (inside : x≤q) : Matches x := by
    simpa only [show q-((q-x).toNat:Int)=x by omega] using (past (q-x).toNat).1
  let s:=T+(-q).toNat+(-D).toNat+1
  have late : T≤s := by dsimp [s];omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with neg|pos
  · have sees:=west (-(s:Int)) (by dsimp [s];omega) s late
    rw [(edge s).1,(edge (s+H)).2 _ (by omega)] at sees
    contradiction
  · let x:= -((s+H:Nat):Int)-D
    have sees:=west x (by dsimp [x,s];omega) s late
    rw [show x+D= -((s+H:Nat):Int) by dsimp [x];omega,(edge (s+H)).1,
      (edge s).2 _ (by dsimp [x];omega)] at sees
    contradiction

/-- Distinct depths cannot agree eventually in both components of their
adjacent pair of normalized column histories. Each agreement may begin at
its own arbitrary time. -/
def Pairs (w : Nat→Stream) :=
  ∀ a b : Nat,a<b → ¬(Agrees (w a) (w b) ∧ Agrees (w (a+1)) (w (b+1)))

theorem pairs (f : Local) (lp : LeftPerm f) (u : World) (dyn : Evolves f u)
    (edge : Edge u) : Pairs (norm u) := by
  rintro a b ab ⟨⟨p,first⟩,⟨r,second⟩⟩
  let T:=max (p+a) (r+a+1)
  have eq:=velocity f lp u dyn edge T (b-a) ((b-a:Nat):Int) a (by
    intro t ht
    have obs:=(first (t-a) (by dsimp [T] at ht;omega)).symm
    simpa only [norm,show t-a+a=t by dsimp [T] at ht;omega,
      show t-a+b=t+(b-a) by dsimp [T] at ht;omega,
      show (a:Int)+((b-a:Nat):Int)=b by omega] using obs) (by
    intro t ht
    have obs:=(second (t-(a+1)) (by dsimp [T] at ht;omega)).symm
    simpa only [norm,show t-(a+1)+(a+1)=t by dsimp [T] at ht;omega,
      show t-(a+1)+(b+1)=t+(b-a) by dsimp [T] at ht;omega,Nat.cast_add,Nat.cast_one,
      show (a:Int)+1+((b-a:Nat):Int)=b+1 by omega] using obs)
  omega

/-- A late column in a fresh eventual-equality class exists after every
finite initial collection of columns. -/
def NewTails (w : Nat→Stream) :=
  ∀ N : Nat,∃ k : Nat,N<k ∧ ∀ j≤N,¬Agrees (w k) (w j)

theorem infinite_classes (w : Nat→Stream) (separate : Pairs w) : NewTails w := by
  classical
  intro N
  by_contra! stop
  have choose_ (k : Nat) : ∃j : Fin (N+1),Agrees (w k) (w j.val) := by
    by_cases early : k≤N
    · exact ⟨⟨k,by omega⟩,0,fun t _=>rfl⟩
    · obtain ⟨j,low,copy⟩:=stop k (by omega)
      exact ⟨⟨j,by omega⟩,copy⟩
  let label (k : Nat):=(choose_ k).choose
  have meet {a b : Nat} (eq : label a=label b) : Agrees (w a) (w b) := by
    obtain ⟨A,la⟩:= (choose_ a).choose_spec
    obtain ⟨B,lb⟩:= (choose_ b).choose_spec
    refine ⟨max A B,fun t late=>?_⟩
    have same:=congrArg (fun v : Fin (N+1)=>w v.val t) eq
    exact (la t (by omega)).trans (same.trans (lb t (by omega)).symm)
  obtain ⟨a,b,diff,both⟩:=Finite.exists_ne_map_eq_of_infinite (fun k : Nat=>(label k,label (k+1)))
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact separate a b lt ⟨meet (congrArg Prod.fst both),meet (congrArg Prod.snd both)⟩
  · exact separate b a gt ⟨meet (congrArg Prod.fst both.symm),meet (congrArg Prod.snd both.symm)⟩

private theorem actual_read (t j : Nat) : site blank central t j=cell t (j:Int) := by
  induction t generalizing j with
  | zero => cases j with
    | zero => rfl
    | succ j => exact (Rule30Diagonals.cell_eq_false_of_gt 0 _ (by omega)).symm
  | succ t ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [tick,ih,ih,ih,cell,show ((j+1:Nat):Int)-1=(j:Int) by omega,
        show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

/-- On the actual nonlinear singleton, successive ordered pairs remain
distinct even after discarding arbitrarily long finite temporal prefixes. -/
theorem singleton : Pairs (fun k=>(E^[k]) central) ∧ NewTails (fun k=>(E^[k]) central) := by
  have id_ : (fun k=>(E^[k]) central)=norm cell := by
    funext k t;rw [power,actual_read];rfl
  rw [id_]
  have split:=pairs rule (fun a b c d h=>Bool.xor_left_inj.mp h) cell (fun _ _=>rfl)
    (fun t=>⟨cell_left_edge t,cell_eq_false_of_lt t⟩)
  exact ⟨split,infinite_classes _ split⟩

/-- The official Rule 150 singleton also has infinitely many tail classes
and pairwise distinct neighboring pairs, with a permanently black center. -/
theorem rule150 :
    (∀ t,run g150 t 0=true) ∧ Pairs (norm (run g150)) ∧ NewTails (norm (run g150)) := by
  let f (l a b : Bool):=xor l (g150 a b)
  have split:=pairs f (fun l z a b h=>Bool.xor_left_inj.mp h) (run g150) (fun _ _=>rfl)
    (fun t=>⟨run_left_edge g150 rfl rfl t,run_eq_false_of_lt g150 rfl t⟩)
  exact ⟨center150,split,infinite_classes _ split⟩

end Rule30Submission.EastTail
