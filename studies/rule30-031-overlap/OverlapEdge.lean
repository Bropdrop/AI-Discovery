import OverlapLive

namespace Rule30Submission.OverlapEdge
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission SourceMemory LineageHull

private theorem rim (t : Nat) (late : 2≤t) :
    cell t (-(t:Int)+1)=true ∧ cell t (-(t:Int)+2)=false := by
  obtain ⟨s,rfl⟩ : ∃ s,t=s+2 := ⟨t-2,by omega⟩
  have a:=D_one (s+1)
  have b:=D_step 0 (s+1)
  rw [D_zero,D_one] at b
  constructor
  · change cell (s+2) (1-(s+2:Nat))=true at a
    rwa [show -(s+2:Nat)+(1:Int)=1-(s+2:Nat) by omega]
  · change cell (s+2) (2-(s+2:Nat))=false at b
    rwa [show -(s+2:Nat)+(2:Int)=2-(s+2:Nat) by omega]

/-- The complete genuine two-tick correction has an exact moving western
    edge in both phases. Its one-step source terms already include cancellation. -/
theorem source (t : Nat) (late : 2≤t) :
    Leftmost (Scale.response Q 2 t) (-(t:Int)) := by
  obtain ⟨one,two⟩:=rim t late
  constructor
  · rw [NestBond.actual,NestBond.gate,two,one,cell_eq_false_of_lt t _ (by omega)]; rfl
  · intro x hx
    rw [NestBond.actual,NestBond.gate,cell_eq_false_of_lt t (x-1) (by omega),cell_eq_false_of_lt t x hx]
    by_cases adjacent : x+1= -(t:Int)
    · rw [show x+2= -(t:Int)+1 by omega,one]; rfl
    · rw [cell_eq_false_of_lt t (x+1) (by omega)]
      cases cell t (x+2) <;> rfl

private theorem difference (P t : Nat) (pos : 0<P) (late : 2≤t) :
    Leftmost (Scale.response (AncestralTest.lagged P) 2 t) (-((t+P:Nat):Int)) := by
  have sum (x : Int) : Scale.response (AncestralTest.lagged P) 2 t x=
      xor (Scale.response Q 2 (t+P) x) (Scale.response Q 2 t x) := by
    have e:=Region.linear (fun s=>Q (s+P)) Q 2 t x
    change Scale.response (AncestralTest.lagged P) 2 t x=_ at e
    rw [e]; simp only [NestTransfer.block,show t+1+P=t+P+1 by omega]
  have young:=source t late
  have old:=source (t+P) (by omega)
  exact ⟨by rw [sum,old.1,young.2 _ (by omega)]; rfl,
    fun x hx=>by rw [sum,old.2 x hx,young.2 x (by omega)]; rfl⟩

private theorem west_of (P n t : Nat) (pos : 0<P) (late : 2≤t) (ds : List Nat)
    (sm : ∀ i∈ds,i<n) (x : Int) (far : x≤ -((t+n+P:Nat):Int)) :
    OverlapLive.read P ds t x=false := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    have lt:=sm i List.mem_cons_self
    change xor (Scale.response (AncestralTest.lagged P) 2 (t+i) x) (OverlapLive.read P ds t x)=false
    rw [(difference P (t+i) pos (by omega)).2 x (by omega),ih (fun j hj=>sm j (List.mem_cons_of_mem _ hj))]
    rfl

/-- Every nonempty normalized combination, even with different selections
    on every start, has an exact western pivot. This determines the kernel
    of all finite temporal masks as full spatial rows of the actual singleton. -/
theorem pivot (P t n : Nat) (pos : 0<P) (late : 2≤t) (ds : List Nat) (sm : ∀ i∈ds,i<n) :
    Leftmost (OverlapLive.read P (n::ds) t) (-((t+n+P:Nat):Int)) := by
  have top:=difference P (t+n) pos (by omega)
  refine ⟨?_,?_⟩
  · change xor (Scale.response (AncestralTest.lagged P) 2 (t+n) (-((t+n+P:Nat):Int))) (OverlapLive.read P ds t _) = true
    rw [top.1,west_of P n t pos late ds sm _ le_rfl]; rfl
  · intro x hx
    change xor (Scale.response (AncestralTest.lagged P) 2 (t+n) x) (OverlapLive.read P ds t x) = false
    rw [top.2 x hx,west_of P n t pos late ds sm x (le_of_lt hx)]; rfl

end Rule30Submission.OverlapEdge
