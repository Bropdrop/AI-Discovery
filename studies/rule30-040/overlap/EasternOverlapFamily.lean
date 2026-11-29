import EasternSharedRay

namespace Rule30Submission.EasternOverlapFamily
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30ZeroBoundaryBarriers
open Rule30Submission.EasternFront Rule30Submission.EasternRay Rule30Submission.EasternSharedRay

/-- Three finite solid runs. The Boolean switch adds one eastern endpoint. -/
def middle (h : Nat) (j : Int) := decide (-(h:Int)-1≤j ∧ j≤(h:Int))
def outside (h : Nat) (extra : Bool) (j : Int) :=
  decide (-(h:Int)-2≤j ∧ j≤(h:Int)+1+(if extra then 1 else 0))

private theorem fork (h : Nat) (b : Bool) :
    Timing.westAt (outside h b) (middle h) 0 0 (h+2) ∧
    First (half (outside h b) 0) (half (middle h) 0) 0 (h+1) := by
  have interior (j : Int) (lo : -(h:Int)-1≤j) (hi : j≤(h:Int)) : outside h b j=middle h j := by
    have A : outside h b j=true := by cases b <;> simp only [outside,decide_eq_true_eq] <;> simp <;> omega
    have B : middle h j=true := by simpa only [middle,decide_eq_true_eq] using And.intro lo hi
    exact A.trans B.symm
  have western : outside h b (-(h:Int)-2)≠middle h (-(h:Int)-2) := by
    have A : outside h b (-(h:Int)-2)=true := by cases b <;> simp [outside] <;> omega
    have B : middle h (-(h:Int)-2)=false := by simp [middle];omega
    rw [A,B];decide
  have eastern : outside h b ((h:Int)+1)≠middle h ((h:Int)+1) := by
    have A : outside h b ((h:Int)+1)=true := by cases b <;> simp [outside] <;> omega
    have B : middle h ((h:Int)+1)=false := by simp [middle]
    rw [A,B];decide
  constructor
  · constructor
    · intro j hj;exact interior _ (by omega) (by omega)
    · change outside h b (0-((h+2:Nat):Int))≠middle h (0-((h+2:Nat):Int))
      rw [show (0:Int)-((h+2:Nat):Int)= -(h:Int)-2 by omega]
      exact western
  · refine ⟨by omega,?_,?_⟩
    · intro j hj;exact interior _ (by omega) (by omega)
    · simpa only [half,evol,Int.zero_add,Nat.cast_add,Nat.cast_one] using eastern

private theorem middle_open (h : Nat) : OpenRay (middle h) 0 h := by
  have blank (j : Int) (lo : -(h:Int)≤j) (hi : j≤(h:Int)) : evol (middle h) 1 j=false := by
    change rule (middle h (j-1)) (middle h j) (middle h (j+1))=false
    have l : middle h (j-1)=true := by simp [middle];omega
    have c : middle h j=true := by simp [middle];omega
    rw [l,c];simp [rule]
  have run (s : Nat) (j : Int) (lo : -(h:Int)+(s:Int)≤j) (hi : j+(s:Int)≤(h:Int)) :
      evol (evol (middle h) 1) s j=false := by
    induction s generalizing j with
    | zero => exact blank j (by omega) (by omega)
    | succ s ih =>
      change rule (evol (evol (middle h) 1) s (j-1)) (evol (evol (middle h) 1) s j)
        (evol (evol (middle h) 1) s (j+1))=false
      rw [ih (j-1) (by omega) (by omega),ih j (by omega) (by omega),
        ih (j+1) (by omega) (by omega)];rfl
  intro s hs
  rw [←evol_restart]
  exact run s _ (by omega) (by omega)

/-- For each positive eastern radius h+1 the endpoints separate one site
beyond both short forks. Both western deadlines leave a single slack tick.
All three centers still agree up to and including that common deadline. -/
theorem simultaneous (h : Nat) :
    (∀ b,Timing.westAt (outside h b) (middle h) 0 0 (h+2) ∧
         First (half (outside h b) 0) (half (middle h) 0) 0 (h+1)) ∧
    middle h h=true ∧ middle h ((h:Int)+1)=false ∧
    outside h true ((h:Int)+2)≠outside h false ((h:Int)+2) ∧
    (∀s≤h+2,evol (outside h true) s 0=evol (middle h) s 0) ∧
    (∀s≤h+2,evol (middle h) s 0=evol (outside h false) s 0) := by
  have on : middle h h=true := by simp [middle];omega
  have off : middle h ((h:Int)+1)=false := by simp [middle]
  obtain ⟨wx,ex⟩:=fork h true
  obtain ⟨wz,ez⟩:=fork h false
  have sw : Timing.westAt (middle h) (outside h false) 0 0 (h+2) :=
    ⟨fun j hj=>(wz.1 j hj).symm,Ne.symm wz.2⟩
  have se : First (half (middle h) 0) (half (outside h false) 0) 0 (h+1) :=
    ⟨ez.1,fun j hj=>(ez.2.1 j hj).symm,Ne.symm ez.2.2⟩
  refine ⟨fork h,on,off,?_,(shared_ray _ _ _ 0 h wx sw ex se (by simpa using on)).mpr ⟨middle_open h,?_⟩⟩
  · simp [outside];omega
  · simp [middle]

end Rule30Submission.EasternOverlapFamily
