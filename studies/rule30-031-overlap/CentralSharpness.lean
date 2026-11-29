import CentralWindow

namespace Rule30Submission.CentralSharpness
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CentralFork Rule30Submission.CentralWindow Rule30Submission.CounterLift

private def seedAt (n : Nat) (x : Int) :=
  decide (-(3:Int)≤x ∧ x≤3) && n.testBit (x+3).toNat

private theorem finite_seed (n : Nat) : Bounded (seedAt n) := by
  refine ⟨3,?_⟩
  intro x h
  simp [seedAt,show ¬(-(3:Int)≤x ∧ x≤3) by omega]

private def exhibits (n : Nat) (v : Word) (a b c z : Bool) : Prop :=
  let u:=evol (seedAt n)
  clock u 0 0=v ∧ (block u 0 0,block u 0 1,block u 0 2)=(a,b,c) ∧
    (u 0 1,u 1 1,u 2 1)=(false,false,z)
private instance (n : Nat) (v : Word) (a b c z : Bool) : Decidable (exhibits n v a b c z) := by
  unfold exhibits; infer_instance

private theorem witnesses :
    exhibits 1 ⟨false,false,false,true⟩ false false false false ∧
    exhibits 64 ⟨false,false,false,true⟩ false false false true ∧
    exhibits 68 ⟨false,true,false,false⟩ false true false false ∧
    exhibits 5 ⟨false,true,false,false⟩ false true false true ∧
    exhibits 69 ⟨false,true,false,true⟩ false true true false ∧
    exhibits 4 ⟨false,true,false,true⟩ false true true true := by decide +kernel

/-- Every exceptional record admits either continuation in genuine Rule 30
    rows supported on [-3,3]. These finite examples are claims about four
    center samples and three block samples only. -/
theorem sharp (v : Word) (a b c z : Bool) (exc : exception v a b c) :
    ∃ u : Int→Bool, Bounded u ∧ clock (evol u) 0 0=v ∧
      (block (evol u) 0 0,block (evol u) 0 1,block (evol u) 0 2)=(a,b,c) ∧
      (evol u 0 1,evol u 1 1,evol u 2 1)=(false,false,z) := by
  obtain ⟨p,q,r,s,y,w⟩:=witnesses
  rcases exc with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> cases e <;> cases z
  · exact ⟨_,finite_seed 1,p⟩
  · exact ⟨_,finite_seed 64,q⟩
  · exact ⟨_,finite_seed 68,r⟩
  · exact ⟨_,finite_seed 5,s⟩
  · exact ⟨_,finite_seed 69,y⟩
  · exact ⟨_,finite_seed 4,w⟩

end Rule30Submission.CentralSharpness
