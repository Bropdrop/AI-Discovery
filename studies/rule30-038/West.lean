import R037

namespace Rule30Submission.WestReturn
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- A black center followed by a spatial white interval has a solid
predecessor interval. Its outer western bit exactly complements the next
row's western face. The exterior on both sides is free. -/
theorem black_parent (v : Int→Bool) (b : Nat) (p : Int) (d : Nat) (positive : 0<d)
    (black : evol v b p=true)
    (void_ : ∀ q : Int,p-(d:Int)<q → q<p+d → evol v (b+1) q=false) :
    (∀ q : Int, p-d≤q → q≤p+d-2 → evol v b q=true) ∧
    (∀ j : Nat,j≤d → evol v b (p-j)=true) ∧
    evol v b (p-(d+1:Nat))= !evol v (b+1) (p-d) := by
  have west (j : Nat) (cap : j≤d) : evol v b (p-j)=true := by
    induction j with
    | zero => simpa using black
    | succ j ih =>
      rw [show p-((j+1:Nat):Int)=p-j-1 by omega,Rule30FiniteConfigs.evol_left,
        void_ _ (by omega) (by omega),ih (by omega),Bool.true_or]; rfl
  have east (j : Nat) (cap : j+2≤d) : evol v b (p+j)=true := by
    induction j with
    | zero => simpa using black
    | succ j ih =>
      have prev:=ih (by omega)
      have a:=void_ (p+j+1) (by omega) (by omega)
      have c:=void_ (p+j+2) (by omega) (by omega)
      rw [evol,show p+(j:Int)+1-1=p+j by omega,prev] at a
      rw [evol,show p+(j:Int)+2-1=p+j+1 by omega] at c
      change evol v b (p+((j+1:Nat):Int))=true
      rw [show p+((j+1:Nat):Int)=p+j+1 by omega]
      cases h:evol v b (p+j+1) <;> simp_all [rule,show p+(j:Int)+1+1=p+j+2 by omega]
  refine ⟨?_,west,?_⟩
  · intro q low high
    by_cases neg:q≤p
    · simpa only [show p-(((p-q).toNat:Nat):Int)=q by omega] using west (p-q).toNat (by omega)
    · simpa only [show p+(((q-p).toNat:Nat):Int)=q by omega] using east (q-p).toNat (by omega)
  · rw [show p-((d+1:Nat):Int)=p-d-1 by omega,Rule30FiniteConfigs.evol_left,west d le_rfl,
        Bool.true_or,Bool.xor_true]

/-- With a white run continuing through the first possible arrival, the
nearest occupied eastern site exactly measures the preceding western black
run. With either terminal color there is an exact XOR for its terminal bit. -/
theorem coupled_faces (v : Int→Bool) (b : Nat) (p : Int) (d : Nat) (positive : 0<d)
    (black : evol v b p=true)
    (white : ∀ h<d,evol v ((b+1)+h) p=false)
    (east : ∀ j : Nat,0<j → j<d → evol v (b+1) (p+j)=false) :
    (∀ j : Nat,j≤d → evol v b (p-j)=true) ∧
    evol v b (p-(d+1:Nat))= !(xor (evol v ((b+1)+d) p) (evol v (b+1) (p+d))) := by
  obtain ⟨near,read⟩:=Arrival.paired_faces v (b+1) p d positive white east
  have region (q : Int) (lo : p-(d:Int)<q) (hi : q<p+d) : evol v (b+1) q=false := by
    rcases lt_trichotomy q p with less|rfl|more
    · simpa only [show p-(((p-q).toNat:Nat):Int)=q by omega] using near (p-q).toNat (by omega) (by omega)
    · simpa using white 0 positive
    · simpa only [show p+(((q-p).toNat:Nat):Int)=q by omega] using east (q-p).toNat (by omega) (by omega)
  obtain ⟨_,inner,edge⟩:=black_parent v b p d positive black region
  refine ⟨inner,?_⟩
  rw [edge,←read,xor_xor_cancel]

/-- Every proposed singleton period produces arbitrarily late regeneration
events. The two old rows agree on a whole solid black interval but one western
black run ends at d and the other extends strictly farther. -/
theorem recurring (T P N : Nat) (positive : 0<P) (per : ∀t≥T,cell (t+P) 0=cell t 0) :
    ∃ b d : Nat,N≤b ∧ 0<d ∧ d≤P ∧
      (∀ x : Int, -(d:Int)≤x → x≤(d:Int)-2 → cell b x=true ∧ cell (b+P) x=true) ∧
      (∀ j : Nat,j≤d → cell b (-(j:Int))=true ∧ cell (b+P) (-(j:Int))=true) ∧
      cell b (-((d+1:Nat):Int))≠cell (b+P) (-((d+1:Nat):Int)) ∧
      (∀ x : Int,-(d:Int)<x → x<d → cell (b+1) x=false ∧ cell (b+P+1) x=false) ∧
      cell (b+1) (d:Int)≠cell (b+P+1) (d:Int) := by
  obtain ⟨a,d,late,lo,hi,black,void_,left_,right_⟩:=Arrival.singleton_shells T P (max N T+1) positive per
  let b:=a-1
  have clock : b+1=a := by dsimp [b];omega
  have later : b+P+1=a+P := by omega
  have lit : cell (b+P) 0=true := (per b (by dsimp [b];omega)).trans black
  have fa:=black_parent seed b 0 d lo (by simpa [evol_seed,b] using black) (fun q l h=>by
    rw [evol_seed,clock];exact (void_ q (by omega) (by omega)).1)
  have fb:=black_parent seed (b+P) 0 d lo (by simpa [evol_seed] using lit) (fun q l h=>by
    rw [evol_seed,later];exact (void_ q (by omega) (by omega)).2)
  simp only [evol_seed,Int.zero_sub,Int.zero_add,clock,later] at fa fb
  refine ⟨b,d,by dsimp [b];omega,lo,hi,fun x l h=>⟨fa.1 _ l h,fb.1 _ l h⟩,
    fun j h=>⟨fa.2.1 _ h,fb.2.1 _ h⟩,?_,?_,?_⟩
  · rw [fa.2.2,fb.2.2];simpa using left_
  · rw [clock,later];exact void_
  · rw [clock,later];exact right_

end Rule30Submission.WestReturn
