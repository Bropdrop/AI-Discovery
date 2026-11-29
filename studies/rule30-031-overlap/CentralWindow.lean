import CentralFork

namespace Rule30Submission.CentralWindow
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceDecoder Rule30Submission.CentralFork

structure Word where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

/-- The source is the genuine four-emission block at a single fixed site. -/
def clock (u : History) (x : Int) (t : Nat) : Word := ⟨u t x,u (t+1) x,u (t+2) x,u (t+3) x⟩
private def strip (u : History) (x : Int) (t : Nat) : Word :=
  ⟨u t (x+1),u t (x+2),u t (x+3),u t (x+4)⟩

private def raw (v w : Word) :=
  let r:=rule v.a w.a w.b
  let s:=rule w.a w.b w.c
  let z:=rule w.b w.c w.d
  let n:=rule v.b r s
  let e:=rule r s z
  ((w.a,r,read w.a v.a v.b w.b,read r v.b v.c s,read n v.c v.d e),n)

private def output (u : History) (x : Int) (t : Nat) :=
  (u t (x+1),u (t+1) (x+1),block u x t,block u x (t+1),block u x (t+2))

private theorem actual (u : History) (law : Genuine u) (t : Nat) (x : Int) :
    raw (clock u x t) (strip u x t)=(output u x t,u (t+2) (x+1)) := by
  have e1 (s : Nat) : u (s+1) (x+1)=rule (u s x) (u s (x+1)) (u s (x+2)) := by
    rw [law,add_sub_cancel_right,show x+1+1=x+2 by omega]
  have e2 (s : Nat) : u (s+1) (x+2)=rule (u s (x+1)) (u s (x+2)) (u s (x+3)) := by
    rw [law,show x+2-1=x+1 by omega,show x+2+1=x+3 by omega]
  have e3 (s : Nat) : u (s+1) (x+3)=rule (u s (x+2)) (u s (x+3)) (u s (x+4)) := by
    rw [law,show x+3-1=x+2 by omega,show x+3+1=x+4 by omega]
  simp only [raw,clock,strip,output,extraction u law,show t+2=t+1+1 by omega,
    e1 (t+1),e2 (t+1),e1 t,e2 t,e3 t]

/-- In bit order from earliest to latest: 0001/000, 0100/010, 0101/011. -/
def exception (v : Word) (a b c : Bool) : Prop :=
  (v=⟨false,false,false,true⟩ ∧ (a,b,c)=(false,false,false)) ∨
  (v=⟨false,true,false,false⟩ ∧ (a,b,c)=(false,true,false)) ∨
  (v=⟨false,true,false,true⟩ ∧ (a,b,c)=(false,true,true))

private instance (v : Word) (a b c : Bool) : Decidable (exception v a b c) := by
  unfold exception; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem classification (v w z : Word) (same : (raw v w).1=(raw v z).1)
    (diff : (raw v w).2≠(raw v z).2) :
    w.a=false ∧ (raw v w).1.2.1=false ∧
    exception v (raw v w).1.2.2.1 (raw v w).1.2.2.2.1 (raw v w).1.2.2.2.2 := by
  rcases v with ⟨a,b,c,d⟩
  rcases w with ⟨r,s,t,u⟩
  rcases z with ⟨i,j,k,l⟩
  decide +revert

/-- At the same full temporal phase, an aperiodic one-bit history eventually
    exhibits distinct continuations of the same two-bit state. -/
private theorem fork {r : Nat→Bool} (non : ¬EventuallyPeriodic r) (P N : Nat) (pos : 0<P) :
    ∃ t≥N,∃ k, 0<k ∧ r (t+k*P)=r t ∧ r (t+k*P+1)=r (t+1) ∧ r (t+k*P+2)≠r (t+2) := by
  by_contra! step
  obtain ⟨i,j,lt,_,same⟩:=pigeonhole 2 (fun i=>[r (N+i*P),r (N+i*P+1)]) (by simp)
  have e:=List.cons.inj same
  have f:=List.cons.inj e.2
  let A:=N+i*P
  let k:=j-i
  have time : A+k*P=N+j*P := by
    dsimp [A,k]; rw [Nat.sub_mul]; have h:=Nat.mul_le_mul_right P (show i≤j by omega); omega
  have positive : 0<k := by dsimp [k]; omega
  have late_ : N≤A := by dsimp [A]; omega
  have agree (s : Nat) : r (A+s+k*P)=r (A+s) := by
    induction s using Nat.twoStepInduction with
    | zero => simpa only [Nat.add_zero,time] using e.1.symm
    | one => simpa only [show A+1+k*P=N+j*P+1 by omega] using f.1.symm
    | more s h g =>
      have h' : r (A+s+k*P+1)=r (A+s+1) := by
        simpa only [show A+s+k*P+1=A+(s+1)+k*P by omega,show A+s+1=A+(s+1) by omega] using g
      have n:=step (A+s) (by omega) k positive h h'
      rwa [show A+s+k*P+2=A+(s+2)+k*P by omega,show A+s+2=A+(s+2) by omega] at n
  exact non ⟨A,k*P,Nat.mul_pos positive pos,fun t ht=>by
    simpa only [show A+(t-A)=t by omega] using agree (t-A)⟩

/-- Every joint period must contain at arbitrarily late starts one of three
    exceptional center/block profiles. -/
theorem profiles (x : Int) (T P : Nat) (pos : 0<P)
    (ctr : ∀t≥T,cell (t+P) x=cell t x)
    (src : ∀t≥T,block cell x (t+P)=block cell x t) (N : Nat) :
    ∃ t≥N,cell t (x+1)=false ∧ cell (t+1) (x+1)=false ∧
      exception (clock cell x t) (block cell x t) (block cell x (t+1)) (block cell x (t+2)) := by
  have no : ¬EventuallyPeriodic (fun t=>cell t (x+1)) :=
    fun h=>jen x (x+1) (by omega) ⟨⟨T,P,pos,ctr⟩,h⟩
  obtain ⟨t,late_,k,_,e,f,diff⟩:=fork no P (max T N) pos
  let a:=t+k*P
  have c (i : Nat) : cell (a+i) x=cell (t+i) x := by
    rw [show a+i=t+i+k*P by dsimp [a]; omega]
    exact periodic_mul (f:=fun t=>cell t x) (T:=T) ctr k _ (by omega)
  have b (i : Nat) : block cell x (a+i)=block cell x (t+i) := by
    rw [show a+i=t+i+k*P by dsimp [a]; omega]
    exact periodic_mul (f:=block cell x) (T:=T) src k _ (by omega)
  have law : Genuine cell:=fun _ _=>rfl
  have ca : cell a x=cell t x := by simpa only [Nat.add_zero] using c 0
  have ba : block cell x a=block cell x t := by simpa only [Nat.add_zero] using b 0
  have clocks : clock cell x a=clock cell x t := by rw [clock,clock,ca,c 1,c 2,c 3]
  have ou : output cell x t=output cell x a := by
    change cell a (x+1)=cell t (x+1) at e
    change cell (a+1) (x+1)=cell (t+1) (x+1) at f
    rw [output,output,e,f,ba,b 1,b 2]
  have spec:=actual cell law a x
  rw [clocks] at spec
  have st:=actual cell law t x
  have same : (raw (clock cell x t) (strip cell x t)).1=(raw (clock cell x t) (strip cell x a)).1 :=
    (congrArg Prod.fst st).trans (ou.trans (congrArg Prod.fst spec).symm)
  have nxt : (raw (clock cell x t) (strip cell x t)).2≠(raw (clock cell x t) (strip cell x a)).2 := by
    rw [st,spec]; exact Ne.symm diff
  have h:=classification _ _ _ same nxt
  rw [st] at h
  exact ⟨t,by omega,h⟩

def excluded (v : Word) : Prop :=
  v≠⟨false,false,false,true⟩ ∧ v≠⟨false,true,false,false⟩ ∧ v≠⟨false,true,false,true⟩

/-- A candidate center containing neither 0001 nor 010 on its late tail
    forces genuine nonperiodicity of the complete central coarse source. -/
theorem central_nonperiodic (x : Int) (per : EventuallyPeriodic (fun t=>cell t x))
    (S : Nat) (avoid : ∀t≥S,excluded (clock cell x t)) : ¬EventuallyPeriodic (block cell x) := by
  intro src
  obtain ⟨T,P,p,c,b⟩:=common_period per src
  obtain ⟨t,late_,_,_,exc⟩:=profiles x T P p c b S
  have a:=avoid t late_
  rcases exc with h|h|h
  · exact a.1 h.1
  · exact a.2.1 h.1
  · exact a.2.2 h.1

/-- At least one temporal parity of the genuine center block survives. -/
theorem parity (x : Int) (per : EventuallyPeriodic (fun t=>cell t x))
    (S : Nat) (avoid : ∀t≥S,excluded (clock cell x t)) :
    ¬EventuallyPeriodic (fun t=>block cell x (2*t)) ∨
    ¬EventuallyPeriodic (fun t=>block cell x (2*t+1)) := by
  by_contra! both
  obtain ⟨T,P,pos,ev,od⟩:=common_period both.1 both.2
  apply central_nonperiodic x per S avoid
  refine ⟨2*T,2*P,by omega,?_⟩
  intro t late_
  rcases (by omega : t=2*(t/2) ∨ t=2*(t/2)+1) with eqn|eqn
  · simpa only [show 2*(t/2+P)=t+2*P by omega,←eqn] using ev (t/2) (by omega)
  · simpa only [show 2*(t/2+P)+1=t+2*P by omega,←eqn] using od (t/2) (by omega)

end Rule30Submission.CentralWindow
