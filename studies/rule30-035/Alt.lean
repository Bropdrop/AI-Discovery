import R034

namespace Rule30Submission.HiddenPast
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift
open Rule30Submission.AncestryDegree

private def guard : List Bool := [false,true,false,false,true,true]

private theorem finish (p : Bool × Bool) : scan p guard=(false,false) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem splitScan (w v : List Bool) (p : Bool × Bool) :
    scan p (w++v)=scan (scan p w) v := List.foldl_append

private theorem prefixState (w v : List Bool) :
    state (w++v) w.length=scan (false,false) w := by
  have aux (q : List Bool) (n : Nat) (le : n≤q.length) :
      state q n=scan (false,false) (q.take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have lt : n<q.length := by omega
      rw [state,ih (by omega),List.take_add_one]
      simp only [scan,List.foldl_append,List.getElem?_eq_getElem lt]
      rfl
  simpa using aux (w++v) w.length (by simp)

private theorem zero_after (w : List Bool) (end0 : state w w.length=(false,false))
    (n : Nat) (ge : w.length≤n) : state w n=(false,false) := by
  induction n,ge using Nat.le_induction with
  | base => exact end0
  | succ n ge ih => simp [state,List.getElem?_eq_none ge,ih,back]

private theorem diagMarkers (bits : List Bool) (e : Bool) :
    scan (e,e) (markers bits)=(e || bits.any id,e || bits.any id) := by
  induction bits generalizing e with
  | nil => simp [markers,scan]
  | cons b r ih =>
    change scan (back false (back false (back b (e,e)))) (markers r)=_
    cases e <;> cases b
    · simpa [back] using ih false
    · simpa [back] using ih true
    · simpa [back] using ih true
    · simpa [back] using ih true

private theorem zeros (n : Nat) (e : Bool) :
    scan (e,e) (List.replicate n false)=(e,e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change scan (back false (e,e)) _=_
    cases e <;> exact ih

private theorem markerLength (bits : List Bool) : (markers bits).length=3*bits.length := by
  induction bits with
  | nil => rfl
  | cons b r ih => simp [markers,ih]; omega

def east (bits : List Bool) := [true,true,true] ++ markers bits

def common (H : Nat) (c : Nat→Bool) := List.ofFn (fun i : Fin (2*H+1) =>
  conf (fun _=>false) c ((H:Int)-i.val))

def word (H : Nat) (c : Nat→Bool) (bits : List Bool) :=
  east bits ++ common H c ++ guard

def rightEnd (H : Nat) (bits : List Bool) : Int := (east bits).length+H

def output (H : Nat) (c : Nat→Bool) (bits : List Bool) (x : Int) :=
  target (word H c bits) (x-rightEnd H bits)

def input (H : Nat) (c : Nat→Bool) (bits : List Bool) (x : Int) :=
  predRow (word H c bits) (x-rightEnd H bits)

private theorem width (bits : List Bool) : (east bits).length=3+3*bits.length := by
  simp [east,markerLength]; omega

theorem transition (H : Nat) (c : Nat→Bool) (bits : List Bool) :
    evol (input H c bits) 1=output H c bits := by
  funext x
  have h:=congrFun (decodes (word H c bits)) (x-rightEnd H bits)
  simpa only [evol,output,input,show x-1-rightEnd H bits=x-rightEnd H bits-1 by omega,
    show x+1-rightEnd H bits=x-rightEnd H bits+1 by omega] using h

private theorem word_length (H : Nat) (c : Nat→Bool) (bits : List Bool) :
    (word H c bits).length=(east bits).length+(2*H+1)+6 := by
  simp [word,common,guard]; omega

theorem finite (H : Nat) (c : Nat→Bool) (bits : List Bool) : Bounded (input H c bits) := by
  let w:=word H c bits
  have end0 : state w w.length=(false,false) := by
    have val:=prefixState w []
    simp only [List.append_nil] at val
    rw [val]
    exact (splitScan _ guard _).trans (finish _)
  let E:=rightEnd H bits
  have ep : 0≤E := by dsimp [E,rightEnd]; omega
  refine ⟨w.length+E.toNat,fun x off=>?_⟩
  change (state w (-(x-E)).toNat).1=false
  rcases off with lo|hi
  · rw [zero_after _ end0 _ (by omega)]
  · rw [Int.toNat_of_nonpos (by omega : -(x-E)≤0)]; rfl

/-- All choices give exactly the same full row on the prescribed window. -/
theorem window (H : Nat) (c : Nat→Bool) (bits : List Bool) (x : Int)
    (lo : -(H:Int)≤x) (hi : x≤H) :
    output H c bits x=conf (fun _=>false) c x := by
  let j:Nat:=((H:Int)-x).toNat
  have hj : j<2*H+1 := by dsimp [j]; omega
  have e : (-(x-rightEnd H bits)).toNat=(east bits).length+j := by dsimp [j,rightEnd]; omega
  simp only [output,target,ite_eq_right (show ¬0<x-rightEnd H bits by dsimp [rightEnd]; omega),e]
  rw [word,List.append_assoc,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [common]; omega),List.getElem?_eq_getElem (by simp [common]; omega)]
  simp only [common,Option.getD_some,List.getElem_ofFn]
  congr 1
  dsimp [j]
  omega

theorem future (H : Nat) (c : Nat→Bool) (bits : List Bool) (t : Nat) (ht : t≤H) :
    evol (input H c bits) (1+t) 0=c t := by
  rw [CounterLift.shift,transition]
  exact (light (output H c bits) _ t 0 (fun x lo hi=>window H c bits x (by omega) (by omega))).trans
    ((realize (fun _=>false) c).2 t)

private theorem split_common (H : Nat) (c : Nat→Bool) :
    ∃ r : List Bool,common H c=List.replicate H false++r := by
  refine ⟨(common H c).drop H,?_⟩
  apply (List.take_append_drop H (common H c)).symm.trans
  congr 1
  apply List.ext_getElem
  · simp [common]; omega
  · intro i h₁ h₂
    simp only [List.getElem_take,List.getElem_replicate]
    have lt : i<H := by simpa using h₂
    simp only [common,List.getElem_ofFn]
    exact (realize (fun _=>false) c).1 _ (by omega)

/-- The single old bit depends on all remote markers even after the common
new window and all its prescribed future center readings have been fixed. -/
theorem previous (H : Nat) (c : Nat→Bool) (bits : List Bool) :
    input H c bits 0=bits.any id := by
  obtain ⟨r,hr⟩:=split_common H c
  let a:=east bits++List.replicate H false
  have decomposition : word H c bits=a++(r++guard) := by simp [a,word,hr,List.append_assoc]
  have en : (-(0-rightEnd H bits)).toNat=a.length := by simp [rightEnd,a]; omega
  simp only [input,predRow,en,decomposition,prefixState]
  have mid : scan (false,false) (east bits)=(bits.any id,bits.any id) := by
    rw [east,splitScan]
    change scan (false,false) (markers bits)=_
    simpa using diagMarkers bits false
  rw [show scan (false,false) a=scan (scan (false,false) (east bits)) (List.replicate H false) by
      exact splitScan ..,mid,zeros]

/-- The whole one-tick output has the same two occupied endpoints for all
assignments with the same marker count. -/
theorem endpoints (H : Nat) (c : Nat→Bool) (bits : List Bool) :
    SeedInvariant.Hull (output H c bits) (-(H:Int)-6) (3+3*(bits.length:Int)+H) := by
  let E := rightEnd H bits
  have eqE : E=3+3*(bits.length:Int)+H := by dsimp [E,rightEnd]; rw [width]; omega
  rw [←eqE]
  have len := word_length H c bits
  have ep : 0≤E := by dsimp [E,rightEnd]; omega
  refine ⟨?_,?_,?_⟩
  · change target (word H c bits) (-(H:Int)-6-E)=true
    rw [target,ite_eq_right (by omega)]
    let p:=east bits++common H c
    have plen : p.length=(east bits).length+(2*H+1) := by simp [p,common]
    have idx : (-(-(H:Int)-6-E)).toNat=p.length+5 := by dsimp [E,rightEnd]; omega
    rw [idx]
    change (p++guard)[p.length+5]?.getD false=true
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  · change target (word H c bits) (E-E)=true
    rw [sub_self]
    rfl
  · intro x off
    change target (word H c bits) (x-E)=false
    rcases off with lo|hi
    · have far : (word H c bits).length≤(-(x-E)).toNat := by dsimp [E,rightEnd]; omega
      rw [target,ite_eq_right (by omega),List.getElem?_eq_none far]; rfl
    · rw [target,ite_eq_left (by omega)]

private theorem marker_site (bits : List Bool) (j : Nat) (lt : j<bits.length) :
    (markers bits)[3*j]?=bits[j]? := by
  induction bits generalizing j with
  | nil => simp at lt
  | cons b l ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have small : j<l.length := by simpa using lt
      simpa only [markers,show 3*(j+1)=3*j+1+1+1 by omega,List.getElem?_cons_succ]
        using ih j small

/-- Each free input assignment variable is a distinct *single output site*,
at least three sites east of the common window. -/
theorem remote (H : Nat) (c : Nat→Bool) (bits : List Bool) (j : Nat) (lt : j<bits.length) :
    output H c bits ((H:Int)+3*((bits.length:Int)-j))=bits[j] := by
  have site : (H:Int)+3*((bits.length:Int)-j)-rightEnd H bits= -(3+3*(j:Int)) := by
    dsimp [rightEnd]; rw [width]; omega
  rw [output,site,target,ite_eq_right (by omega)]
  have ii : (-(-(3+3*(j:Int)))).toNat=3+3*j := by omega
  rw [ii]
  have len : 3+3*j<(east bits).length := by rw [width]; omega
  rw [word,List.append_assoc,List.getElem?_append_left len]
  change ([true,true,true]++markers bits)[3+3*j]?.getD false=bits[j]
  rw [List.getElem?_append_right (by simp),show (3+3*j)-[true,true,true].length=3*j by simp,
    marker_site bits j lt,List.getElem?_eq_getElem lt]; rfl

/-- Every multilinear polynomial that recognizes a *white predecessor
center* on these genuine outputs contains the full degree-m monomial. -/
theorem inverse_degree (H m : Nat) (c : Nat→Bool) (terms : Finset (Finset (Fin m)))
    (rep : ∀ s : Finset (Fin m), let bits:=List.ofFn (fun i : Fin m=>decide (i∈s))
      AncestryDegree.eval terms s=if input H c bits 0=false then 1 else 0) :
    (Finset.univ : Finset (Fin m))∈terms := by
  apply AncestryDegree.full_degree m terms
  intro s
  let bits:=List.ofFn (fun i : Fin m=>decide (i∈s))
  have e:=rep s
  change AncestryDegree.eval terms s=(if input H c bits 0=false then 1 else 0) at e
  rw [previous] at e
  change (finiteImage (guarded bits) → _) ∧ (¬finiteImage (guarded bits) → _)
  rw [guarded_image]
  constructor <;> intro h <;> simpa [h] using e

end Rule30Submission.HiddenPast
