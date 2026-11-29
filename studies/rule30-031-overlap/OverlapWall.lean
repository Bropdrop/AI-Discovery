import OverlapOrbit

namespace Rule30Submission.OverlapWall
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates
open Rule30Submission SourceMemory Scale AncestralSymmetric OverlapOrbit

private def reg (u : Int → Bool) : List Bool := [u 23,u 24,u 25,u 26,u 27,u 28,u 29]

private def lockedBit (w t : Nat) : Bool := w.testBit (t%12)

private theorem west22 (t : Nat) : field t 22=lockedBit 3823 t := by
  change ((_:BitVec 12).getLsbD (t%12))=_
  have e : ∀ i : Fin 12,field i.val 22=lockedBit 3823 i.val := by decide +kernel
  simpa only [field,lockedBit,Nat.mod_mod] using e ⟨t%12,by omega⟩

private theorem west23 (t : Nat) : field t 23=lockedBit 160 t := by
  have e : ∀ i : Fin 12,field i.val 23=lockedBit 160 i.val := by decide +kernel
  simpa only [field,lockedBit,Nat.mod_mod] using e ⟨t%12,by omega⟩

private def phaseWords : List (List Nat) := [
  [2,10,18,34,58,66,74,82,98,106],
  [6,10,26,42,54,62,70,74,90,94,102,118,122,126],
  [2,10,18,26,42,58,66,74,82,90,106,122],
  [6,10,26,42,62,70,74,90,94,102,106,122,126],
  [2,10,26,42,58,66,74,90,106,122],
  [7,11,27,43,71,75,91,103,107,123],
  [8,24,40,56,72,88,104,120],
  [13,29,45,77,93,109,125],
  [4,20,36,68,84,100,116],
  [14,22,54,62,78,86,110,118,126],
  [2,18,34,50,66,82,114],
  [6,30,54,62,70,94,102,118,126]]

private def unpack (n : Nat) := (List.range 7).map n.testBit

private def states : List (Nat × List Bool) := phaseWords.zipIdx.flatMap
  (fun (ws,t) => ws.map (fun w=>(t,unpack w)))

/-- Every permitted word presents exactly the required western output and stays
    within the finite state set under either possible eastern boundary input. -/
private theorem closed : ∀ s∈states, s.2.headD false=lockedBit 160 s.1 ∧
    ∀ b : Bool, ((s.1+1)%12,lin3 (lockedBit 3823 s.1 :: (s.2 ++ [b])))∈states := by
  decide +kernel

private theorem initial : (0,reg seedRow)∈states := by decide +kernel

private theorem step (v : Int→Bool) (t : Nat) :
    reg (evol v (t+1))=lin3 (evol v t 22 :: (reg (evol v t) ++ [evol v t 30])) := rfl

/-- Seven fixed initial cells at sites 23 through 29 close the periodic western
    half-plane to arbitrary eastern input. No part of the eastern tail is used. -/
theorem chamber (v : Int→Bool) (start : ∀ x≤29,v x=seedRow x) (t : Nat) :
    ∀ x≤22,evol v t x=field t x := by
  suffices h : (∀ x≤22,evol v t x=field t x) ∧ (t%12,reg (evol v t))∈states from h.1
  induction t with
  | zero =>
    have r : reg v=reg seedRow := by simp only [reg,start 23 (by decide),start 24 (by decide),
      start 25 (by decide),start 26 (by decide),start 27 (by decide),start 28 (by decide),
      start 29 (by decide)]
    exact ⟨fun x hx=>start x (by omega),r.symm ▸ initial⟩
  | succ t ih =>
    have cert:=closed _ ih.2
    have neighbor : evol v t 23=field t 23 := by
      rw [west23]; simpa only [reg,List.headD_cons,lockedBit,Nat.mod_mod] using cert.1
    have cover (x : Int) (h : x≤23) : evol v t x=field t x := by
      rcases (by omega : x≤22 ∨ x=23) with small|eq
      · exact ih.1 x small
      · subst x; exact neighbor
    refine ⟨?_,?_⟩
    · intro x hx
      rw [evol,update,cover _ (by omega),cover _ (by omega),cover _ (by omega)]
    · rw [step,ih.1 22 (by decide),west22]
      simpa only [lockedBit,Nat.mod_mod,show (t%12+1)%12=(t+1)%12 by omega]
        using cert.2 (evol v t 30)

/-- The stationary center stays lag-silent and the two-tick nonlinear correction
    fires on every overlapping start, regardless of all sites to the right of 29. -/
theorem right_tail (v : Int→Bool) (start : ∀ x≤29,v x=seedRow x) (m t : Nat) :
    let P:=12*m+6
    delta v P t 0=false ∧ balanced (delta v P) t 0=true ∧
      response (qdelta v P) 2 (t+2) 0=true := by
  let P:=12*m+6
  have agree (s : Nat) (x : Int) (h : x≤22) : evol v s x=evol seedRow s x :=
    (chamber _ start s _ h).trans (history s x).symm
  have dv (s : Nat) (x : Int) (h : x≤22) : delta v P s x=delta seedRow P s x := by
    simp only [delta,agree _ _ h]
  have qv (s : Nat) (x : Int) (h : x≤21) : qdelta v P s x=qdelta seedRow P s x := by
    simp only [qdelta,Collision.bond,agree _ x (by omega),agree _ (x+1) (by omega)]
  have ref:=all_starts m t
  refine ⟨(dv t 0 (by decide)).trans ref.1,?_,?_⟩
  · change balanced (delta v P) t 0=true
    simp only [balanced,dv _ 0 (by decide),dv _ (0-2) (by decide),dv _ (0+2) (by decide)]
    exact ref.2.1
  · change response (qdelta v P) 2 (t+2) 0=true
    have target : response (qdelta seedRow P) 2 (t+2) 0=true := ref.2.2
    rw [NestTransfer.block] at target ⊢
    simp only [L,three,qv _ 0 (by decide),qv _ (0-1) (by decide),qv _ (0+1) (by decide)]
    exact target

/-- The untouched chamber on the left and an explicitly aperiodic eastern tail:
    starting at site 30 the black sites are exactly the perfect squares. -/
def squareTail (x : Int) := if x≤29 then seedRow x else
  (List.range (x.toNat+1)).any (fun j => j*j==x.toNat)

theorem no_eastern_period (M P : Nat) (positive : 0<P) :
    ∃ x : Nat, M≤x ∧ squareTail x=true ∧ squareTail ((x+P:Nat):Int)=false := by
  let n:=M+P+30
  let x:=n*n
  have large : 30≤n := by dsimp [n]; omega
  have nn : n≤x := by dsimp [x]; nlinarith
  refine ⟨x,by dsimp [n] at nn; omega,?_,?_⟩
  · have gt : ¬(x:Int)≤29 := by omega
    simp only [squareTail,ite_eq_right gt,Int.toNat_natCast,List.any_eq_true,List.mem_range,
      beq_iff_eq]
    exact ⟨n,by omega,rfl⟩
  · have gt : ¬(↑(x+P):Int)≤29 := by omega
    simp only [squareTail,ite_eq_right gt,Int.toNat_natCast,List.any_eq_false,List.mem_range,beq_iff_eq]
    intro j _
    by_cases h : j≤n
    · have hj:=Nat.mul_self_le_mul_self h
      dsimp [x]; omega
    · have hj:=Nat.mul_self_le_mul_self (show n+1≤j by omega)
      have pn : P≤n := by dsimp [n]; omega
      dsimp [x]; nlinarith

theorem square_correction (m t : Nat) :
    let P:=12*m+6
    delta squareTail P t 0=false ∧ balanced (delta squareTail P) t 0=true ∧
      response (qdelta squareTail P) 2 (t+2) 0=true :=
  right_tail _ (fun _ h=>ite_eq_left h) m t

end Rule30Submission.OverlapWall
