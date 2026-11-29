import R034

namespace Rule30Submission.StripesGap
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.ResetTail Rule30Submission.EpochEther

private theorem localPhase (t : Nat) (x : Int) (j : Nat) :
    ether t (x+j)=ether (t%8) ((x%4)+j) := by
  unfold ether
  rw [Nat.mod_mod,show (x+(j:Int))%4=(x%4+(j:Int))%4 by omega]

private theorem oddTable : ∀ t : Fin 8,∀ x : Fin 4, t.val%2=1 →
    ether t.val (x.val:Int)=false →
      ether t.val ((x.val:Int)+1)=true ∧ ether t.val ((x.val:Int)+2)=true ∧
      ether t.val ((x.val:Int)+3)=true ∧ ether t.val ((x.val:Int)+4)=false := by decide

private theorem oddRun (t : Nat) (x : Int) (odd : t%2=1) (white : ether t x=false) :
    ether t (x+1)=true ∧ ether t (x+2)=true ∧ ether t (x+3)=true ∧ ether t (x+4)=false := by
  let i : Fin 4:=⟨(x%4).toNat,by omega⟩
  have base : (i.val:Int)=x%4 := by dsimp [i]; omega
  have zero:=localPhase t x 0
  simp only [Nat.cast_zero,Int.add_zero] at zero
  have h:=oddTable ⟨t%8,by omega⟩ i (by change (t%8)%2=1;omega) (by rw [base,←zero];exact white)
  rw [base] at h
  exact ⟨(localPhase t x 1).trans h.1,(localPhase t x 2).trans h.2.1,
    (localPhase t x 3).trans h.2.2.1,(localPhase t x 4).trans h.2.2.2⟩

/-- Odd rows consist of isolated white sites between blocks of three black
sites. None of the synchronizing words occurs anywhere on an odd row. -/
theorem odd_avoids (t : Nat) (odd : t%2=1) (q : Int) (a : Nat) :
    ¬Reset (ether t) q (3*a+1) := by
  rintro ⟨white,after_,ones⟩
  obtain ⟨_,two,_,four⟩:=oddRun t q odd white
  by_cases first : a=0
  · subst a
    rw [show q+((3*0+1:Nat):Int)+1=q+2 by omega,two] at after_
    contradiction
  · have hit:=ones 3 (by omega)
    rw [show q+((3:Nat):Int)+1=q+4 by omega,four] at hit
    contradiction

private theorem evenTable : ∀ t : Fin 8,∀ x : Fin 4, t.val%2=0 →
    ∃ i : Fin 4,ether t.val ((x.val:Int)+i.val)=false ∧
      ether t.val ((x.val:Int)+(i.val+1:Nat))=true ∧
      ether t.val ((x.val:Int)+(i.val+2:Nat))=false := by decide

private theorem even_hit (t : Nat) (even : t%2=0) (x : Int) :
    ∃ i : Fin 4,Reset (ether t) (x+i.val) 1 := by
  let k : Fin 4:=⟨(x%4).toNat,by omega⟩
  have base : (k.val:Int)=x%4 := by dsimp [k]; omega
  obtain ⟨i,z,o,e⟩:=evenTable ⟨t%8,by omega⟩ k (by change (t%8)%2=0;omega)
  rw [base,←localPhase] at z o e
  refine ⟨i,z,?_,fun j hj=>?_⟩
  · simpa only [show x+(i.val:Int)+(1:Nat)+1=x+((i.val+2:Nat):Int) by omega] using e
  · have h : j=0 := by omega
    subst j
    simpa only [Nat.cast_zero,Int.add_zero, Nat.cast_add,Nat.cast_one,Int.add_assoc] using o

/-- Every two-time, six-site rectangle in this *one and the same* genuine
Rule 30 history contains an entire shortest inverse reset. -/
theorem all_boxes (T : Nat) (x : Int) : ∃ t : Nat,T≤t ∧ t≤T+1 ∧ ∃ q : Int,
    x≤q ∧ q+2≤x+5 ∧ Reset (ether t) q 1 := by
  let t:=T+T%2
  obtain ⟨i,mark⟩:=even_hit t (by dsimp [t]; omega) x
  exact ⟨t,by dsimp [t];omega,by dsimp [t];omega,x+i.val,by omega,by have h:=i.isLt;omega,mark⟩

/-- No consecutive pair of rows contains two admissible resets, even if
their spatial sites, lengths and relative order are entirely unrestricted. -/
theorem no_successive (t : Nat) (x y : Int) (a b : Nat) :
    ¬(Reset (ether t) x (3*a+1) ∧ Reset (ether (t+1)) y (3*b+1)) := by
  rintro ⟨f,g⟩
  by_cases odd : t%2=1
  · exact odd_avoids t odd x a f
  · exact odd_avoids (t+1) (by omega) y b g

theorem clock (t : Nat) (x : Int) : ether (t+8) x=ether t x := by
  unfold ether
  rw [show (t+8)%8=t%8 by omega]

/-- Five-tick center disagreement persists beyond every transient. -/
theorem five_gap (N : Nat) : ∃ t≥N,ether (t+5) 0≠ether t 0 := by
  refine ⟨8*N,by omega,?_⟩
  unfold ether
  rw [show (8*N+5)%8=5 by omega,show 8*N%8=0 by omega]
  decide

end Rule30Submission.StripesGap
