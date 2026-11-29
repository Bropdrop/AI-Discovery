import Geometry
import Genealogy

namespace Rule30Submission.DeepShadow
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission ProbeKernel Geometry SeedInvariant Rule30Submission.Collision

/-- Move every queried cell back to the same initial seed by first running k
extra ticks. Spatial coordinates and the local Boolean observer are kept. -/
def retime (k : Nat) (p : Probe) : Probe := ⟨p.cells.map (fun c=>(k+c.1,c.2)),p.readout⟩

private theorem shifted (k : Nat) (v : Row) (ps : List Probe) :
    parity v (ps.map (retime k))=parity (evol v k) ps := by
  have each (p : Probe) : observe v (retime k p)=observe (evol v k) p := by
    simp [observe,retime,List.map_map,Function.comp_def,CounterLift.shift]
  induction ps with
  | nil => rfl
  | cons a l ih =>
    change xor (observe v (retime k a)) (parity v (l.map (retime k)))=xor (observe (evol v k) a) (parity (evol v k) l)
    rw [each,ih]

private theorem pull {m D : Nat} (k : Nat) {tests : Fin m→List Probe} (small : Local D tests) :
    Local (D+2*k) (fun j=>(tests j).map (retime k)) := by
  intro j p mem
  obtain ⟨a,yes,rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,bound⟩ := small j a yes
  refine ⟨l-k,?_⟩
  intro x hx
  obtain ⟨c,inside,left_,right_⟩ := hx
  obtain ⟨d,belongs,rfl⟩ := List.mem_map.mp inside
  have lo:=bound (d.2-d.1) ⟨d,belongs,le_rfl,by omega⟩
  have hi:=bound (d.2+d.1) ⟨d,belongs,by omega,le_rfl⟩
  dsimp only at left_ right_
  omega

private theorem solo (b k : Nat) : evol (cell b) k=cell (b+k) := by
  funext x
  have eig : evol seed b=cell b:=funext (evol_seed b)
  rw [←eig,←CounterLift.shift,evol_seed]

/-- Even requiring k genuine ticks of finite ancestry at the testing age
does not identify the singleton from this observation class. B is the
older radius and B+k the testing radius. The width allowance is explicit.
Each local readout may depend nonlinearly on its spacetime samples. -/
theorem retained (k m D H W R B : Nat)
    (room : k+H+W+1+m*(D+2*k+1)+R<B) (tests : Fin m→List Probe) (small : Local D tests) :
    ∃ v : Row, Hull v (-(B:Int)) B ∧
      let w:=evol v k
      Hull w (-((B+k:Nat):Int)) (B+k:Nat) ∧ Outside w ∧
      (∀ j, parity w (tests j)=parity (cell (B+k)) (tests j)) ∧
      (∀ t≤H,∀ x : Int,-(W:Int)≤x → x≤W → evol w t x=cell (B+k+t) x) ∧
      (∀ t : Nat,∀ x : Int,x≤ -((B+k:Nat):Int)-t+R ∨ ((B+k:Nat):Int)+t-R≤x →
        evol w t x=cell (B+k+t) x) := by
  obtain ⟨v,hull,out,checks,middle,collars,_⟩ :=
    Geometry.compensated m (D+2*k) (k+H) W R B room _ (pull k small)
  refine ⟨v,hull,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add,neg_add_rev,sub_eq_add_neg,Int.add_comm] using edges v _ _ hull k
  · rintro ⟨a,s,y,hit⟩
    exact out ⟨k+a,s,y,fun x=>(CounterLift.shift v k a x).trans (hit x)⟩
  · intro j
    rw [←solo B k,←shifted,←shifted]
    exact checks j
  · intro t ht x lo hi
    rw [←CounterLift.shift,Nat.add_assoc]
    exact middle (k+t) (by omega) x lo hi
  · intro t x band
    rw [←CounterLift.shift,Nat.add_assoc]
    exact collars (k+t) x (by omega)

end Rule30Submission.DeepShadow
