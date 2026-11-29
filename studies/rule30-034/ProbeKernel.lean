import ProbeDefs
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.ProbeKernel
open Ruliology.CellularAutomata.Rule30Realization

private theorem agrees (f g : Int→Bool) (p : Probe)
    (same : ∀ x,touches p x → f x=g x) : observe f p=observe g p := by
  apply congrArg p.readout
  apply List.map_congr_left
  intro c mem
  exact CounterLift.light f g c.1 c.2 (fun x low high => same _ ⟨c,mem,low,high⟩)

private theorem mask_agrees {k : Nat} (v : Int→Bool) (pos : Fin k→Int) (p : Probe)
    (a b : Fin k→Bool) (same : ∀ i,touches p (pos i) → a i=b i) :
    observe (toggle v pos a) p=observe (toggle v pos b) p := by
  apply agrees
  intro x touch
  have eqv : (∃ i,pos i=x ∧ a i=true) ↔ ∃ i,pos i=x ∧ b i=true := by
    constructor
    · rintro ⟨i,ix,on⟩
      exact ⟨i,ix,(same i (ix ▸ touch)).symm.trans on⟩
    · rintro ⟨i,ix,on⟩
      exact ⟨i,ix,(same i (ix ▸ touch)).trans on⟩
  simp only [toggle,propext eqv]

private theorem no_flip {k : Nat} (v : Int→Bool) (pos : Fin k→Int) :
    toggle v pos (fun _=>false)=v := by funext x; simp [toggle]

private theorem unary (f : Bool→Bool) (a b : Bool) :
    f (xor a b)=xor (xor (f a) (f b)) (f false) := by
  cases a <;> cases b <;> simp [Bool.xor_comm]

private theorem elementary {k : Nat} (v : Int→Bool) (pos : Fin k→Int) (p : Probe)
    (one : ∀ i l,touches p (pos i) → touches p (pos l) → i=l) (a b : Fin k→Bool) :
    observe (toggle v pos (fun i=>xor (a i) (b i))) p =
      xor (xor (observe (toggle v pos a) p) (observe (toggle v pos b) p)) (observe v p) := by
  by_cases exists_ : ∃ i,touches p (pos i)
  · obtain ⟨i,hi⟩:=exists_
    let F (bit : Bool):=observe (toggle v pos (fun _=>bit)) p
    have model (c : Fin k→Bool) : observe (toggle v pos c) p=F (c i) :=
      mask_agrees _ _ _ _ _ (fun j hj => congrArg c (one j i hj hi))
    have zero : F false=observe v p := congrArg (fun row=>observe row p) (no_flip v pos)
    rw [model,model,model,←zero]
    exact unary F (a i) (b i)
  · have ignore (c : Fin k→Bool) : observe (toggle v pos c) p=observe v p := by
      have z:=mask_agrees v pos p c (fun _=>false) (fun i hi => (exists_ ⟨i,hi⟩).elim)
      rwa [no_flip] at z
    rw [ignore,ignore,ignore,Bool.xor_self,Bool.false_xor]

private theorem combine {k : Nat} (v : Int→Bool) (pos : Fin k→Int) (ps : List Probe)
    (sep : ∀ p,p∈ps → ∀ i l,touches p (pos i) → touches p (pos l) → i=l) (a b : Fin k→Bool) :
    parity (toggle v pos (fun i=>xor (a i) (b i))) ps =
      xor (xor (parity (toggle v pos a) ps) (parity (toggle v pos b) ps)) (parity v ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change xor (observe _ p) (parity _ ps) =
      xor (xor (xor (observe _ p) (parity _ ps)) (xor (observe _ p) (parity _ ps)))
        (xor (observe _ p) (parity _ ps))
    rw [elementary _ _ _ (sep p List.mem_cons_self) a b,
      ih (fun q mem=>sep q (List.mem_cons_of_mem p mem))]
    simp [Bool.xor_left_comm,Bool.xor_comm]

/-- Every allowed parity test is affine in the defect switches. Each local
    reading depends on at most one switch, regardless of its truth table. -/
theorem affine {m k : Nat} (v : Int→Bool) (pos : Fin k→Int) (tests : Fin m→List Probe)
    (sep : Separated pos tests) (a b : Fin k→Bool) (j : Fin m) :
    parity (toggle v pos (fun i=>xor (a i) (b i))) (tests j) =
      xor (xor (parity (toggle v pos a) (tests j)) (parity (toggle v pos b) (tests j)))
          (parity v (tests j)) :=
  combine v pos (tests j) (sep j) a b

/-- More separated defect switches than parity tests guarantee a nonempty
    switch pattern matching every test on the very same reference row. -/
theorem kernel {m : Nat} (v : Int→Bool) (pos : Fin (m+1)→Int) (tests : Fin m→List Probe)
    (sep : Separated pos tests) :
    ∃ a : Fin (m+1)→Bool,(∃ i,a i=true) ∧ ∀ j,parity (toggle v pos a) (tests j)=parity v (tests j) := by
  let reading (a : Fin (m+1)→Bool) (j : Fin m) := parity (toggle v pos a) (tests j)
  have small : Fintype.card (Fin m→Bool)<Fintype.card (Fin (m+1)→Bool) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨a,b,ne,same⟩:=Fintype.exists_ne_map_eq_of_card_lt reading small
  refine ⟨fun i=>xor (a i) (b i),?_,?_⟩
  · by_contra missing
    apply ne
    funext i
    by_contra neq
    exact missing ⟨i,(by decide : ∀ u w : Bool,u≠w → xor u w=true) _ _ neq⟩
  · intro j
    rw [affine v pos tests sep a b j,show parity (toggle v pos a) (tests j) =
      parity (toggle v pos b) (tests j) from congrFun same j,Bool.xor_self,Bool.false_xor]

/-- Adjacent sites can interact through the genuine Rule 30 quadratic term.
    Even a single *linear* probe at the next time can violate affinity. -/
theorem overlap_control :
    let v := fun _ : Int=>false
    let pos := fun i : Fin 2=>(i.val:Int)
    let p : Probe := ⟨[(1,0)],fun xs=>xs.headD false⟩
    let a := fun i : Fin 2=>decide (i.val=0)
    let b := fun i : Fin 2=>decide (i.val=1)
    observe (toggle v pos (fun i=>xor (a i) (b i))) p ≠
      xor (xor (observe (toggle v pos a) p) (observe (toggle v pos b) p)) (observe v p) := by
  decide +kernel

end Rule30Submission.ProbeKernel
