import R031

namespace Rule30Submission.CentralFork
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.SourceDecoder Rule30Submission.Scale

/-- The complete two-tick nonlinear forcing at the observed site x. -/
def block (u : History) (x : Int) (t : Nat) := response (emission u) 2 t x

/-- When both r and the next center d are white, the second eastern cell w
    is invisible to this sampling tick. At every other gate its coefficient is one. -/
def read (r c d w : Bool) := if r then xor d w else if d then xor c w else c

theorem extraction (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    block u x t=read (u t (x+1)) (u t x) (u (t+1) x) (u t (x+2)) := by
  rw [block,NestTransfer.block]
  simp only [emission,L,three,law t x,law t (x+1),add_sub_cancel_right,sub_add_cancel,
    show x+1+1=x+2 by omega]
  exact (by decide : ∀ l c r w : Bool,
    xor (rule l c r && rule c r w) (xor (l && c) (xor (c && r) (r && w)))=
      read r c (rule l c r) w) _ _ _ _

/-- A black bit hidden at the white gate remains black one tick later on the
    second eastern column, imposing a second equation on the same block stream. -/
theorem next_visible (u : History) (law : Genuine u) (x : Int) (t : Nat)
    (east : u t (x+1)=false) (white : u (t+1) x=false) (hidden : u t (x+2)=true) :
    block u x (t+1)=xor (!(u t x)) (u (t+2) x) := by
  rw [extraction u law,law t (x+1),law t (x+2),add_sub_cancel_right,
    show x+2-1=x+1 by omega,show x+1+1=x+2 by omega,east,hidden,white]
  exact (by decide : ∀ c f g : Bool,
    read (rule c false true) false f (rule false true g)=xor (!c) f) _ _ _

private theorem fork {r : Nat→Bool} (non : ¬EventuallyPeriodic r) (P N : Nat) (pos : 0<P) :
    ∃ t≥N,∃ k, 0<k ∧ r (t+k*P)=r t ∧ r (t+k*P+1)≠r (t+1) := by
  by_contra! fixed
  apply non
  have times : ∃ a≥N,∃ k,0<k ∧ r (a+k*P)=r a := by
    by_cases h : r (N+P)=r N
    · exact ⟨N,le_rfl,1,by decide,by simpa only [Nat.one_mul] using h⟩
    by_cases j : r (N+2*P)=r N
    · exact ⟨N,le_rfl,2,by decide,j⟩
    refine ⟨N+P,by omega,1,by decide,?_⟩
    rw [Nat.one_mul,show N+P+P=N+2*P by omega]
    exact (by decide : ∀ a b d : Bool,a≠d → b≠d → a=b) _ _ _ j h
  obtain ⟨a,late_,k,pk,eqn⟩:=times
  have copy (s : Nat) : r (a+s+k*P)=r (a+s) := by
    induction s with
    | zero => simpa only [Nat.add_zero] using eqn
    | succ s ih =>
      have h:=fixed (a+s) (by omega) k pk ih
      simpa only [show a+s+k*P+1=a+(s+1)+k*P by omega,show a+s+1=a+(s+1) by omega] using h
  exact ⟨a,k*P,Nat.mul_pos pk pos,fun t ht=>by simpa only [show a+(t-a)=t by omega] using copy (t-a)⟩

private theorem east (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    u (t+1) (x+1)=rule (u t x) (u t (x+1)) (u t (x+2)) := by
  rw [law,add_sub_cancel_right,show x+1+1=x+2 by omega]

/-- Beneath joint eventual periodicity the genuine singleton must branch in
    the same phase, with a two-tick certificate crossing the temporal parities.
    The second eastern bits differ even though the two block observations agree. -/
theorem recurrent (x : Int) (T P : Nat) (pos : 0<P)
    (ctr : ∀t≥T,cell (t+P) x=cell t x)
    (src : ∀t≥T,block cell x (t+P)=block cell x t) (N : Nat) :
    ∃ t≥max T N,∃ k, 0<k ∧
      cell t (x+1)=false ∧ cell (t+k*P) (x+1)=false ∧ cell (t+1) x=false ∧
      cell t (x+2)≠cell (t+k*P) (x+2) ∧
      block cell x t=cell t x ∧ block cell x (t+1)=xor (!(cell t x)) (cell (t+2) x) := by
  have non : ¬EventuallyPeriodic (fun t=>cell t (x+1)) :=
    fun h=>jen x (x+1) (by omega) ⟨⟨T,P,pos,ctr⟩,h⟩
  obtain ⟨t,late_,k,pk,same,change_⟩:=fork non P (max T N) pos
  let a:=t+k*P
  have c (i : Nat) : cell (a+i) x=cell (t+i) x := by
    rw [show a+i=t+i+k*P by dsimp [a]; omega]
    exact periodic_mul (f:=fun t=>cell t x) (T:=T) ctr k _ (by omega)
  have b (i : Nat) : block cell x (a+i)=block cell x (t+i) := by
    rw [show a+i=t+i+k*P by dsimp [a]; omega]
    exact periodic_mul (f:=block cell x) (T:=T) src k _ (by omega)
  have law : Genuine cell:=fun _ _=>rfl
  have c0 : cell a x=cell t x := by simpa only [Nat.add_zero] using c 0
  have b0 : block cell x a=block cell x t := by simpa only [Nat.add_zero] using b 0
  change cell a (x+1)=cell t (x+1) at same
  change cell (a+1) (x+1)≠cell (t+1) (x+1) at change_
  rw [east cell law x a,east cell law x t,c0,same] at change_
  rw [extraction cell law x a,extraction cell law x t,c0,c 1,same] at b0
  have hw : cell t (x+1)=false ∧ cell (t+1) x=false ∧ cell t (x+2)≠cell a (x+2) :=
    (by decide : ∀ c r d w z : Bool, rule c r z≠rule c r w → read r c d z=read r c d w →
      r=false ∧ d=false ∧ w≠z) _ _ _ _ _ change_ b0
  refine ⟨t,late_,k,pk,hw.1,same.trans hw.1,hw.2.1,hw.2.2,?_,?_⟩
  · rw [extraction cell law,hw.1,hw.2.1]; rfl
  · cases v : cell t (x+2) with
    | true => exact next_visible cell law x t hw.1 hw.2.1 v
    | false =>
      have j : cell a (x+2)=true := by cases g : cell a (x+2) <;> simp_all
      have res:=next_visible cell law x a (same.trans hw.1) ((c 1).trans hw.2.1) j
      rwa [b 1,c0,c 2] at res

end Rule30Submission.CentralFork
