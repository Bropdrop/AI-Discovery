import MonoidCore

namespace Rule30Submission.PairedRun
open ClockMonoid

variable {Q : Type}

def follows (A : Bool → Rel Q) (w : List Bool) (u : Nat→Q) : Prop :=
  ∀ i (h : i<w.length), A w[i] (u i) (u (i+1))

/-- The two paths start and finish at one state. Their output disagreement
must occur at an emitted source label, strictly before the common endpoint. -/
def conflict (A : Bool → Rel Q) (l : Q → Bool) (w : List Bool) (z : Q) : Prop :=
  ∃ u v : Nat → Q, u 0=z ∧ u w.length=z ∧ v 0=z ∧ v w.length=z ∧
    follows A w u ∧ follows A w v ∧ ∃ i<w.length,l (u i)≠l (v i)

private def flag (d : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => flag d n || d n

private theorem flag_iff (d : Nat → Bool) (n : Nat) : flag d n=true ↔ ∃ i<n,d i=true := by
  induction n with
  | zero => simp [flag]
  | succ n ih =>
    rw [flag,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,lt,on⟩|on)
      · exact ⟨i,by omega,on⟩
      · exact ⟨n,by omega,on⟩
    · rintro ⟨i,le,on⟩
      by_cases small : i<n
      · exact Or.inl ⟨i,small,on⟩
      · exact Or.inr (by simpa [show i=n by omega] using on)

/-- Exact synchronized product, including the accumulated OR of every
observed mismatch and the common initial and terminal states. -/
theorem exact_run (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) (z : Q) :
    word (letter A l) w (z,z,false) (z,z,true) ↔ conflict A l w z := by
  rw [path]
  constructor
  · rintro ⟨h,h0,hend,step⟩
    let d (i : Nat) := l (h i).1 != l (h i).2.1
    have fb (i : Nat) (cap : i≤w.length) : (h i).2.2=flag d i := by
      induction i with
      | zero => rw [h0];rfl
      | succ i ih => rw [flag, ←ih (by omega)]; exact (step i (by omega)).2.2
    have lit := fb w.length le_rfl
    rw [hend] at lit
    obtain ⟨i,cap,p⟩ := (flag_iff _ _).mp lit.symm
    exact ⟨fun j=>(h j).1,fun j=>(h j).2.1,congrArg Prod.fst h0,congrArg Prod.fst hend,
      congrArg (fun s : PairState Q=>s.2.1) h0,congrArg (fun s : PairState Q=>s.2.1) hend,
      fun j hj=>(step j hj).1,fun j hj=>(step j hj).2.1,i,cap,by simpa [d] using p⟩
  · rintro ⟨u,v,u0,ue,v0,ve,s,t,i,hu,diff⟩
    let d (j : Nat):=l (u j) != l (v j)
    let h (j : Nat) : PairState Q := (u j,v j,flag d j)
    have on : flag d w.length=true := (flag_iff _ _).mpr ⟨i,hu,by simpa [d] using diff⟩
    exact ⟨h,by simp [h,u0,v0,flag],by simp [h,ue,ve,on],fun j hj=>⟨s j hj,t j hj,rfl⟩⟩

theorem positive_blocks (A : Bool → Rel Q) (l : Q→Bool) (w : List Bool) :
    fork (word (letter A l) w) ↔ ∃ z n,0<n ∧ conflict A l (copies w n) z := by
  simp only [fork,←exact_run,blocks]

end Rule30Submission.PairedRun
