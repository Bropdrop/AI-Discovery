import Ruliology.CellularAutomata.Rule30Realization

namespace Rule30Submission.ResetTail
open Ruliology.CellularAutomata Rule30Jen

def step (f : Int→Bool) (i : Int) := rule (f (i-1)) (f i) (f (i+1))

-- The reset language is the kit's Rule30ResetFreeRuns.AvoidReset (Troy Lowry
-- with OpenAI Codex). Here indices increase eastward on the full line.
def Reset (w : Int→Bool) (i : Int) (n : Nat) : Prop :=
  w i=false ∧ w (i+n+1)=false ∧ ∀ j : Nat,j<n → w (i+j+1)=true

private def pair (f : Int→Bool) (i : Int) := (f i,f (i+1))
private def back (v : Bool) (p : Bool×Bool) := (xor v (p.1 || p.2),p.1)

private theorem read_back (f : Int→Bool) (i : Int) :
    pair f (i-1)=back (step f i) (pair f i) := by
  simp only [step,pair,back,rule,Int.sub_add_cancel,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private def ones : Nat → Bool×Bool → Bool×Bool
  | 0,p => p
  | n+1,p => back true (ones n p)

private theorem clock (k : Nat) (p : Bool×Bool) : ones (3*k+1) p=back true p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)+1=(3*k+1)+3 by omega]
    change back true (back true (back true (ones (3*k+1) p)))=back true p
    rw [ih]
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> rfl

private theorem scan (f : Int→Bool) (i : Int) (n : Nat)
    (on : ∀ j : Nat,j<n → step f (i+j+1)=true) :
    pair f i=ones n (pair f (i+n)) := by
  induction n generalizing i with
  | zero => simp [ones]
  | succ n ih =>
    have h:=ih (i+1) (by
      intro j lt
      rw [show i+1+(j:Int)+1=i+((j+1:Nat):Int)+1 by omega]
      exact on (j+1) (by omega))
    rw [show i+1+(n:Int)=i+((n+1:Nat):Int) by omega] at h
    have a:=read_back f (i+1)
    rw [show i+1-1=i by omega,show step f (i+1)=true by simpa using on 0 (by omega),h] at a
    exact a

/-- A zero, 3k+1 ones, and a zero in the output force a black input cell
    immediately to the west of the block, independently of the two input
    bits at its eastern end. -/
theorem black (f : Int→Bool) (i : Int) (k : Nat)
    (word : Reset (step f) i (3*k+1)) : f (i-1)=true := by
  obtain ⟨l,r,run⟩:=word
  have a:=read_back f i
  have b:=read_back f (i+((3*k+1:Nat):Int)+1)
  rw [show i+((3*k+1:Nat):Int)+1-1=i+((3*k+1:Nat):Int) by omega,r] at b
  rw [l,scan f i _ run,b,clock] at a
  have first:=congrArg Prod.fst a
  apply first.trans
  generalize pair f (i+((3*k+1:Nat):Int)+1)=s
  rcases s with ⟨p,q⟩
  cases p <;> cases q <;> rfl

private theorem west (f g : Int→Bool) (x : Int)
    (equal : ∀ y≥x,step f y=step g y) (n : Nat)
    (end_ : pair f (x+n)=pair g (x+n)) : f x=g x := by
  induction n with
  | zero => simpa [pair] using congrArg Prod.fst end_
  | succ n ih =>
    have prev:=read_back f (x+(n+1:Nat))
    rw [equal _ (by omega),end_,←read_back,
      show x+((n+1:Nat):Int)-1=x+n by omega] at prev
    exact ih prev

/-- A single predecessor mismatch excludes every inverse reset strictly
    east of it in a common output ray. -/
theorem barrier (f g : Int→Bool) (x i : Int) (k : Nat)
    (equal : ∀ y≥x,step f y=step g y) (diff : f x≠g x) (east : x < i) :
    ¬ Reset (step f) i (3*k+1) := by
  intro word
  have other : Reset (step g) i (3*k+1) := by
    obtain ⟨a,b,c⟩:=word
    exact ⟨(equal i (by omega)).symm.trans a,(equal _ (by omega)).symm.trans b,
      fun j lt=>(equal _ (by omega)).symm.trans (c j lt)⟩
  have a:=black f i k word
  have b:=black g i k other
  by_cases immediate : x=i-1
  · exact diff (immediate ▸ a.trans b.symm)
  · have left (r : Int→Bool) (on : r (i-1)=true) : pair r (i-2)=(!step r (i-1),true) := by
      have h:=read_back r (i-1)
      simpa [show i-1-1=i-2 by omega,pair,back,on] using h
    have hit : pair f (i-2)=pair g (i-2) := by rw [left f a,left g b,equal _ (by omega)]
    apply diff (west f g x equal (i-2-x).toNat ?_)
    rwa [show x+((i-2-x).toNat:Int)=i-2 by omega]

/-- A common output tail of inputs differing arbitrarily far east must
    eventually avoid the whole reset language, with one cutoff for all k. -/
theorem forbidden (f g : Int→Bool) (A : Int)
    (outputs : ∀ x≥A,step f x=step g x)
    (far : ∀ B : Int,∃ x≥B,f x≠g x) :
    ∃ B : Int,∀ i≥B,∀ k : Nat,¬ Reset (step f) i (3*k+1) := by
  obtain ⟨x,inside,apart⟩:=far A
  exact ⟨x+1,fun i after k=>barrier f g x i k (fun _ h=>outputs _ (by omega)) apart (by omega)⟩

end Rule30Submission.ResetTail
