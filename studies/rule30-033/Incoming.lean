import FiniteHorizon
import RayEther

namespace Rule30Submission.Incoming
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission ReservoirCount FiniteHorizon

def flip (f : Int→Bool) (q x : Int) := if x=q then !f x else f x

/-- Before the leftmost signal can arrive, the two rows agree locally. -/
private theorem before (f : Int→Bool) (q : Int) (t : Nat) (x : Int) (early : x<q-t) :
    evol (flip f q) t x=evol f t x := by
  apply CounterLift.light
  intro z _ hi
  exact ite_eq_right (show z≠q by omega)

/-- A genuine white leftgoing diagonal is an open transmission path for
the nonlinear Rule 30 update. A flipped bit at q reaches q-h at unit speed. -/
theorem open_ray (f : Int→Bool) (q : Int) (h : Nat)
    (gates : ∀ t<h, evol f t (q-t-1)=false) :
    evol (flip f q) h (q-h)≠evol f h (q-h) := by
  induction h with
  | zero => simp [evol,flip]
  | succ h ih =>
    let x:=q-(h:Int)-1
    have front := ih (fun t ht=>gates t (by omega))
    have mid : evol f h x=false := gates h (by omega)
    have a:=before f q h (x-1) (by dsimp [x]; omega)
    have b:=before f q h x (by dsimp [x]; omega)
    rw [show q-((h+1:Nat):Int)=x by dsimp [x]; omega]
    change rule (evol (flip f q) h (x-1)) (evol (flip f q) h x) (evol (flip f q) h (x+1)) ≠
           rule (evol f h (x-1)) (evol f h x) (evol f h (x+1))
    rw [a,b,mid,show x+1=q-h by dsimp [x]; omega]
    generalize evol f h (x-1)=a
    cases a <;> simpa [rule] using front

/-- A finite cone can realize either terminal word. Both accept the same
prescribed clock through the terminal tick. -/
theorem pair (P H r : Nat) (pos : 0<P) (outside : 2*P<r) (inside : r≤4*P)
    (f : Int→Bool) (clock : Word P)
    (phase : ∀ t≤H,evol f t 0=clock ⟨t%P,Nat.mod_lt _ pos⟩)
    (gates : ∀ t<H,evol f t ((H+r:Nat)- (t:Int)-1)=false)
    (black : ∃ j : Nat,0<j ∧ j≤2*P ∧ evol f H j=true) :
    ∃ uv∈PairTree.candidates P, Coupled.Accepts pos H clock uv.1 ∧ Coupled.Accepts pos H clock uv.2 := by
  let q : Int := (H+r:Nat)
  let g:=flip f q
  let u:=eastWord (4*P) H f
  let v:=eastWord (4*P) H g
  have early (x : Nat) (hx : x<r) : evol g H x=evol f H x := before f q H x (by dsimp [q]; omega)
  have diff : u≠v := by
    intro eq
    have e:=congrFun eq (⟨r-1,by omega⟩ : Fin (4*P))
    change evol f H ((r-1+1:Nat):Int)=evol g H ((r-1+1:Nat):Int) at e
    have tip:=open_ray f q H gates
    rw [show q-(H:Int)=((r-1+1:Nat):Int) by dsimp [q]; omega] at tip
    exact tip e.symm
  have same : shorten (by omega : 2*P≤4*P) u=shorten (by omega : 2*P≤4*P) v := by
    funext i
    exact (early (i.val+1) (by have := i.isLt; omega)).symm
  have marked : RichImage.popMark (4*P) (2*P) 0 u := by
    obtain ⟨j,jp,cap,on⟩:=black
    refine ⟨{j},by simp,?_⟩
    intro z hz
    obtain rfl:=Finset.mem_singleton.mp hz
    refine ⟨jp,cap,?_⟩
    change (if hit : 0<z ∧ z≤4*P then u ⟨z-1,by omega⟩ else false)=true
    rw [dite_eq_left (by omega : 0<z ∧ z≤4*P)]
    change evol f H ((z-1+1:Nat):Int)=true
    simpa only [show z-1+1=z by omega] using on
  refine ⟨(u,v),(PairTree.mem_candidates ..).2 ⟨diff,same,marked⟩,?_,?_⟩
  · exact (Coupled.accepts_iff ..).mpr ⟨f,fun t=>phase t.val (by have := t.isLt; omega),fun _=>rfl⟩
  · refine (Coupled.accepts_iff ..).mpr ⟨g,?_,fun _=>rfl⟩
    intro t
    have cap : t.val≤H := by have := t.isLt; omega
    exact (before f q t.val 0 (by dsimp [q]; omega)).trans (phase t.val cap)

/-- For every horizon and every period parameter divisible by 36, a fixed
nonconstant clock of least period 36 admits two genuine finite cones with
the required 4P/2P geometry. No recurrence of the cone seeds is used. -/
theorem ether_pair (P H : Nat) (pos : 0<P) (divides : 36∣P) :
    ∃ uv∈PairTree.candidates P,
      Coupled.Accepts pos H (fun t=>RayEther.field t.val 0) uv.1 ∧
      Coupled.Accepts pos H (fun t=>RayEther.field t.val 0) uv.2 := by
  let r:=2*P+1+((36-(H+2*P)%36)%36)
  have minP : 36≤P := Nat.le_of_dvd pos divides
  have rp : 2*P<r := by dsimp [r]; omega
  have cap : r≤4*P := by dsimp [r]; omega
  have per : Function.Periodic (fun t:Nat=>RayEther.field t 0) P := by
    obtain ⟨m,hm⟩:=divides
    have times (k t : Nat) : RayEther.field (t+36*k) 0=RayEther.field t 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,RayEther.temporal,ih]
    intro t
    exact hm ▸ times m t
  refine pair P H r pos rp cap (RayEther.field 0) _ ?_ ?_ ?_
  · intro t _
    exact (RayEther.history t 0).trans (per.map_mod_nat t).symm
  · intro t _
    rw [RayEther.history]
    apply RayEther.white
    dsimp [r]
    omega
  · obtain ⟨j,lo,hi,on⟩ := RayEther.black H
    exact ⟨j,lo,by omega,(RayEther.history H _).trans on⟩

end Rule30Submission.Incoming
