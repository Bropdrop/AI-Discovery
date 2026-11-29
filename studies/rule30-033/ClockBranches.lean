import ConeLimit

namespace Rule30Submission.ClockBranches
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.ReservoirCount

private abbrev Bits := BitVec 30
private def width (s : Bool) : Nat := if s then 155 else 84
private def west (v : Bits × Bits) : Bits × Bits :=
  (v.1.rotateRight 1 ^^^ (v.1 ||| v.2),v.1)
private def walk (s : Bool) : Nat → Bits × Bits
  | 0 => (357913941,if s then 93414489 else 426088025)
  | n+1 => west (walk s n)
private theorem closes (s : Bool) : walk s (width s)=walk s 0 := by
  cases s <;> decide +kernel
private def pair (s : Bool) (x : Int) := walk s ((-x)%(width s:Int)).toNat

private theorem backward (s : Bool) (x : Int) : pair s (x-1)=west (pair s x) := by
  let j:=((-x)%(width s:Int)).toNat
  change walk s ((-(x-1))%(width s:Int)).toNat=west (walk s j)
  by_cases end_ : j+1=width s
  · have wrap : ((-(x-1))%(width s:Int)).toNat=0 := by
      cases s <;> dsimp [j,width] at * <;> omega
    rw [wrap,←closes s,←end_,walk]
  · have step_ : ((-(x-1))%(width s:Int)).toNat=j+1 := by
      cases s <;> dsimp [j,width] at * <;> omega
    rw [step_,walk]

private def field (s : Bool) (t x : Int) := (pair s x).1.getLsbD ((t%30).toNat)

private theorem rot (v : Bits) (t : Int) :
    (v.rotateRight 1).getLsbD ((t%30).toNat)=v.getLsbD (((t+1)%30).toNat) := by
  rw [BitVec.getLsbD_rotateRight_of_lt (by decide : 1<30)]
  split
  · congr 1; omega
  · rw [decide_eq_true (by omega : (t%30).toNat<30),Bool.true_and]; congr 1; omega

private theorem update (s : Bool) (t x : Int) :
    field s (t+1) x = rule (field s t (x-1)) (field s t x) (field s t (x+1)) := by
  have l:=congrArg Prod.fst (backward s x)
  have r:=congrArg Prod.snd (backward s (x+1))
  change (pair s (x-1)).1=(pair s x).1.rotateRight 1 ^^^ ((pair s x).1 ||| (pair s x).2) at l
  change (pair s (x+1-1)).2=(pair s (x+1)).1 at r
  rw [show x+1-1=x by omega] at r
  simp only [field,rule,l,BitVec.getLsbD_xor,BitVec.getLsbD_or,rot,r]
  exact (by decide : ∀ a b c : Bool, a=xor (xor a (b || c)) (b || c)) _ _ _

private theorem center (s : Bool) (t : Int) : field s t 0=decide (t%2=0) := by
  have tab : ∀ q : Fin 30,(357913941:Bits).getLsbD q.val = decide (q.val%2=0) := by decide +kernel
  have e:=tab ⟨(t%30).toNat,by omega⟩
  change (357913941:Bits).getLsbD (t%30).toNat=decide ((t%30).toNat%2=0) at e
  have same : ((t%30).toNat%2=0) ↔ (t%2=0) := by omega
  rw [show decide ((t%30).toNat%2=0)=decide (t%2=0) from decide_eq_decide.mpr same] at e
  cases s <;> exact e

def output (side : Bool) (r : Fin 2) : Word 8 :=
  fun j=>field side r.val ((j.val+1:Nat):Int)

def drive (r : Fin 2) : Word 2 := fun j=>decide ((r.val+j.val)%2=0)

private theorem words : ∀ j : Fin 8,
    output false 0 j=(139:Nat).testBit j.val ∧ output true 0 j=(43:Nat).testBit j.val ∧
    output false 1 j=(216:Nat).testBit j.val ∧ output true 1 j=(232:Nat).testBit j.val := by
  decide +kernel

attribute [local irreducible] PairTree.candidates
theorem candidate (r : Fin 2) : (output false r,output true r) ∈ PairTree.candidates 2 := by
  refine (PairTree.mem_candidates 2 (output false r) (output true r)).mpr ⟨?_,?_,?_⟩
  · fin_cases r <;> decide +kernel
  · fin_cases r <;> decide +kernel
  · let x := if r.val=0 then 1 else 4
    refine ⟨{x},by simp,?_⟩
    intro i mem
    obtain rfl := Finset.mem_singleton.mp mem
    fin_cases r <;> decide +kernel

/-- Two genuine complete spacetimes have the same fixed, nonconstant
period-two center. Their words at the specified phase satisfy the original
common nonwhite four-site constraint and disagree by site eight. -/
theorem entire (r : Fin 2) (s : Bool) :
    ConeLimit.Entire (by decide : 0<2) (drive r) (output s r)
      (fun q=>field s (q.1+r.val) q.2) := by
  refine ⟨?_,?_,?_⟩
  · intro t x
    change field s (t+1+r.val) x=_
    rw [show t+1+r.val=t+r.val+1 by omega,update]
  · intro t
    change field s (t+(r.val:Int)) 0=decide ((r.val+(t%2).toNat)%2=0)
    rw [center]
    apply decide_eq_decide.mpr; omega
  · intro j; simp [output]

private theorem evolve (s : Bool) (A : Int) (n : Nat) (j : Int) :
    evol (field s A) n j=field s (A+n) j := by
  induction n generalizing j with
  | zero => simp [evol]
  | succ n ih => rw [evol,ih,ih,ih,Nat.cast_succ,←Int.add_assoc,update]

/-- For either anchored clock and every unbounded depth H, use the same two
genuine tori. The final candidate depends only on H modulo two. Its clock
is fixed relative to the beginning of the observed interval. -/
theorem every_depth (p : Fin 2) (H : Nat) :
    let r : Fin 2 := ⟨(p.val+H)%2,by omega⟩
    (output false r,output true r) ∈ PairTree.candidates 2 ∧
      Coupled.Accepts (by decide) H (drive p) (output false r) ∧
      Coupled.Accepts (by decide) H (drive p) (output true r) := by
  let r : Fin 2 := ⟨(p.val+H)%2,by omega⟩
  have one (s : Bool) : Coupled.Accepts (by decide) H (drive p) (output s r) := by
    refine (Coupled.accepts_iff ..).mpr ⟨field s ((r.val:Int)-H),?_,?_⟩
    · intro t
      rw [evolve,center]
      change decide (((r.val:Int)-H+t.val)%2=0)=decide ((p.val+t.val%2)%2=0)
      apply decide_eq_decide.mpr; dsimp [r]; omega
    · intro j
      rw [evolve,sub_add_cancel]; rfl
  exact ⟨candidate r,one false,one true⟩

/-- All nonconstant words of exact period two are covered, at each depth. -/
theorem all_alternating (c : Word 2) (nonconstant : c 0≠c 1) (H : Nat) :
    ∃ uv∈PairTree.candidates 2, Coupled.Accepts (by decide) H c uv.1 ∧
      Coupled.Accepts (by decide) H c uv.2 := by
  obtain ⟨p,h⟩ : ∃ p : Fin 2,drive p=c := by
    cases e : c 0 with
    | false =>
      have f : c 1=true := Bool.eq_true_of_ne_false (fun n=>nonconstant (e.trans n.symm))
      exact ⟨1,funext (fun j=>by fin_cases j <;> simp_all [drive])⟩
    | true =>
      have f : c 1=false := Bool.eq_false_iff.mpr (fun n=>nonconstant (e.trans n.symm))
      exact ⟨0,funext (fun j=>by fin_cases j <;> simp_all [drive])⟩
  obtain ⟨mem,a,b⟩:=every_depth p H
  exact ⟨_,mem,h ▸ a,h ▸ b⟩

end Rule30Submission.ClockBranches
