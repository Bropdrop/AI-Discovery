import R032

namespace Rule30Submission.BondControl
open Rule30Submission SourceMemory Blocks

/-- A finite solid seed, symmetric about the center. -/
def solid (R : Nat) (x : Int) := decide (-(R:Int)≤x ∧ x≤R)

private theorem all_black (t : Nat) (x : Int) : run (fun _=>true) t x=true := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [run,L,ih]; rfl

private theorem finite_solid (R : Nat) : Bounded (solid R) R := by
  intro x away
  simp [solid,show ¬(-(R:Int)≤x ∧ x≤R) by omega]

private theorem mid_solid (R t : Nat) : run (solid R) t 0=true := by
  have sym : mirror (solid R) := by
    intro x; simp only [solid];
    by_cases e : -(R:Int)≤x ∧ x≤R
    · rw [decide_eq_true e,decide_eq_true (show -(R:Int)≤ -x ∧ -x≤R by omega)]
    · rw [decide_eq_false e,decide_eq_false (show ¬(-(R:Int)≤ -x ∧ -x≤R) by omega)]
  rw [mirror_center _ sym]
  simp [solid]

private theorem inside (R t : Nat) (x : Int) (left_ : -(R:Int)+t≤x) (right_ : x+t≤R) :
    run (solid R) t x=true := by
  induction t generalizing x with
  | zero => simp [run,solid,show -(R:Int)≤x by omega,show x≤R by omega]
  | succ t ih =>
    change three (run (solid R) t (x-1)) (run (solid R) t x) (run (solid R) t (x+1))=true
    rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega)]; rfl

private theorem right_of_singleton (t : Nat) (x : Int) (right_ : (t:Int)<x) :
    run (point 0) t x=false := by
  induction t generalizing x with
  | zero => simp [run,point,show x≠0 by omega]
  | succ t ih =>
    change three (run (point 0) t (x-1)) (run (point 0) t x) (run (point 0) t (x+1))=false
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]; rfl

/-- A dyadic jump creates a triangular gap in the singleton linear field.
    A finite solid seed of radius twice the jump fills the entire same gap
    while sharing the singleton center history permanently. -/
theorem dyadic_gap (r : Nat) :
    Bounded (solid (2*2^r)) (2*2^r) ∧
    (∀ t,run (point 0) t 0=true ∧ run (solid (2*2^r)) t 0=true) ∧
    ∀ s x : Nat,s < x → x+s<2^r →
      run (point 0) (2^r+s) x=false ∧ run (solid (2*2^r)) (2^r+s) x=true ∧
      run (fun _=>true) (2^r+s) x=true := by
  refine ⟨finite_solid _,fun t=>⟨LinearCollision.collision.1 t,mid_solid _ _⟩,?_⟩
  intro s x hx room
  have copy := LinearCollision.copy s x r (by omega) x (by omega) (by omega)
  rw [Nat.add_comm] at copy
  exact ⟨copy.trans (right_of_singleton _ _ (by omega)),inside _ _ _ (by omega) (by omega),all_black _ _⟩

/-- The requested rectangle occurs on the two clocks 16 and 17, even
    with both comparison inputs finitely supported. -/
theorem rectangle :
    (∀ t,run (point 0) t 0=true ∧ run (solid 32) t 0=true ∧ run (fun _=>true) t 0=true) ∧
    ∀ t x : Nat,16≤t → t≤17 → 2≤x → x≤12 →
      run (point 0) t x=false ∧ run (solid 32) t x=true ∧ run (fun _=>true) t x=true := by
  constructor
  · intro t
    exact ⟨LinearCollision.collision.1 t,mid_solid _ _,all_black _ _⟩
  · intro t x tlo thi xlo xhi
    let s:=t-16
    have gap:=(dyadic_gap 4).2.2 s x (by dsimp [s]; omega) (by dsimp [s]; omega)
    rwa [show 2^4+s=t by dsimp [s]; omega] at gap

end Rule30Submission.BondControl
