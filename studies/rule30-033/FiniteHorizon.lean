import MeasureBound
import Coupled
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.FiniteHorizon
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission ReservoirCount CounterLift

def eastWord (k h : Nat) (v : Int→Bool) : Word k :=
  fun i=>evol v h ((i.val+1:Nat):Int)

/-- Every prescribed center clock, including its last sample, is compatible
    at history depth 2P−1 with a genuine candidate on two different finite
    seeds. Each whole 4P-site word comes from the same seed as its clock. -/
theorem admissible (P : Nat) (pos : 0<P) (center : Nat→Bool) :
    let h:=2*P-1
    ∃ a b : Int→Bool, Bounded a ∧ Bounded b ∧ a≠b ∧
      (∀ t≤h,evol a t 0=center t ∧ evol b t 0=center t) ∧
      (eastWord (4*P) h a,eastWord (4*P) h b)∈PairTree.candidates P := by
  classical
  let h:=2*P-1
  have eqh : h+1=2*P := by dsimp [h]; omega
  let target (w : Word (2*P)) (j : Nat) :=
    if j=0 then true else if z : j-1<2*P then w ⟨j-1,z⟩ else false
  choose seed fin clock extn using fun w:Word (2*P) => MeasureBound.realize_suffix_closed h (2*P+1) center (target w)
  let out (w : Word (2*P)) := eastWord (4*P) h (seed w)
  let heads (w : Word (2*P)) : Word h := fun i=>evol (seed w) h ((i.val+1:Nat):Int)
  have black (w : Word (2*P)) : out w ⟨h,by omega⟩=true := by
    simpa only [out,eastWord,Nat.add_zero,target,ite_true] using extn w 0 (by omega)
  have tail_ (w : Word (2*P)) (i : Fin (2*P)) : out w ⟨2*P+i.val,by omega⟩=w i := by
    simpa only [out,eastWord,show h+(i.val+1)+1=2*P+i.val+1 by omega,target,
      ite_eq_right (show i.val+1≠0 by omega),Nat.add_sub_cancel,dite_eq_left i.isLt] using
      extn w (i.val+1) (by omega)
  have small : Fintype.card (Word h)<Fintype.card (Word (2*P)) := by
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨u,v,unequal,same⟩:=Fintype.exists_ne_map_eq_of_card_lt heads small
  have different : out u≠out v := by
    intro equal
    apply unequal
    funext i
    exact (tail_ u i).symm.trans ((congrFun equal ⟨2*P+i.val,by omega⟩).trans (tail_ v i))
  have match_ : shorten (by omega : 2*P≤4*P) (out u)=shorten (by omega) (out v) := by
    funext i
    by_cases early : i.val<h
    · exact congrFun same ⟨i.val,early⟩
    · have e : i.val=h := by omega
      have a : (⟨i.val,by omega⟩ : Fin (4*P))=⟨h,by omega⟩ := Fin.ext e
      change out u ⟨i.val,by omega⟩=out v ⟨i.val,by omega⟩
      rw [a,black,black]
  have marked : RichImage.popMark (4*P) (2*P) 0 (out u) := by
    refine ⟨{2*P},by simp,?_⟩
    intro i m
    obtain rfl:=Finset.mem_singleton.mp m
    refine ⟨by omega,le_refl _,?_⟩
    change (if hit : 0<2*P ∧ 2*P≤4*P then out u ⟨2*P-1,by omega⟩ else false)=true
    rw [dite_eq_left (by omega : 0<2*P ∧ 2*P≤4*P)]
    exact black u
  refine ⟨seed u,seed v,fin u,fin v,fun e=>different (congrArg (eastWord (4*P) h) e),
    fun t ht=>⟨clock u t ht,clock v t ht⟩,?_⟩
  exact (PairTree.mem_candidates P (out u) (out v)).mpr ⟨different,match_,marked⟩

/-- The clipped coupled test retains a candidate even for a fixed prescribed
    periodic clock. The two bounded witnesses above need not be the singleton. -/
theorem survives (P : Nat) (pos : 0<P) (clock : Word P) :
    let h:=2*P-1
    ∃ uv∈PairTree.candidates P, Coupled.Accepts pos h clock uv.1 ∧
      Coupled.Accepts pos h clock uv.2 ∧ Coupled.Joint P h pos uv.1 uv.2 := by
  let h:=2*P-1
  obtain ⟨a,b,_,_,_,both,member⟩:=admissible P pos
    (fun t=>clock ⟨t%P,Nat.mod_lt _ pos⟩)
  have first : Coupled.Accepts pos h clock (eastWord (4*P) h a) :=
    (Coupled.accepts_iff ..).mpr ⟨a,fun t=>(both t.val (by dsimp [h] at *; omega)).1,fun _=>rfl⟩
  have second : Coupled.Accepts pos h clock (eastWord (4*P) h b) :=
    (Coupled.accepts_iff ..).mpr ⟨b,fun t=>(both t.val (by dsimp [h] at *; omega)).2,fun _=>rfl⟩
  exact ⟨_,member,first,second,clock,first,second⟩

end Rule30Submission.FiniteHorizon
