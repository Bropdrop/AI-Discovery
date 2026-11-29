import PairTree
import LimitPair

namespace Rule30Submission.PastDiscrepancy
open Ruliology.CellularAutomata Rule30Jen Rule30Submission
open LimitPair

/-- The coordinate r=0 is the first site strictly east of the center. -/
def off (u v : World) (s : Int) (r : Nat) := u (s,(r+1:Nat)) ≠ v (s,(r+1:Nat))

private def empty (u v : World) (s : Int) := ∀ r, ¬off u v s r
private def edge (u v : World) (s : Int) (r : Nat) :=
  off u v s r ∧ ∀ j, r<j → ¬off u v s j

private def law (u : World) := ∀ s x : Int, u (s+1,x)=rule (u (s,x-1)) (u (s,x)) (u (s,x+1))

private theorem front {u v : World} (du : law u) (dv : law v) {s : Int} {r : Nat}
    (e : edge u v s r) : edge u v (s+1) (r+1) := by
  have same (j : Nat) (hj : r<j) : u (s,(j+1:Nat))=v (s,(j+1:Nat)) := not_ne_iff.mp (e.2 j hj)
  have step (w : World) (hw : law w) (k : Nat) :
      w (s+1,(k+2:Nat))=rule (w (s,(k+1:Nat))) (w (s,(k+2:Nat))) (w (s,(k+3:Nat))) := by
    convert hw s ((k+2:Nat):Int) using 2 <;> push_cast <;> congr 2
    omega
  constructor
  · change u (s+1,(r+2:Nat)) ≠ v (s+1,(r+2:Nat))
    rw [step u du, step v dv, same (r+1) (by omega), same (r+2) (by omega)]
    exact fun eq => e.1 ((by decide : ∀ a b c d : Bool, rule a c d=rule b c d → a=b) _ _ _ _ eq)
  · intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    apply not_ne_iff.mpr
    change u (s+1,(k+2:Nat)) = v (s+1,(k+2:Nat))
    rw [step u du,step v dv,same k (by omega),same (k+1) (by omega),same (k+2) (by omega)]

private theorem clear {u v : World} (du : law u) (dv : law v) (center : ∀ s, u (s,0)=v (s,0))
    {s : Int} (e : empty u v s) : empty u v (s+1) := by
  have same (j : Nat) : u (s,(j:Int))=v (s,(j:Int)) := by
    cases j with
    | zero => exact center s
    | succ j => exact not_ne_iff.mp (e j)
  intro r
  apply not_ne_iff.mpr
  rw [du,dv,show ((r+1:Nat):Int)-1=(r:Int) by omega,show ((r+1:Nat):Int)+1=((r+2:Nat):Int) by omega,
    same r,same (r+1),same (r+2)]

private theorem bounded {u v : World} {s : Int}
    (h : ¬(∀ A, ∃ j≥A, off u v s j)) : empty u v s ∨ ∃ r,edge u v s r := by
  classical
  push Not at h
  obtain ⟨A,cut⟩ := h
  by_cases e : empty u v s
  · exact Or.inl e
  · change ¬∀ r, ¬off u v s r at e
    push Not at e
    obtain ⟨i,hi⟩ := e
    have cap {j} (hj : off u v s j) : j≤A := by
      by_contra! beyond
      exact cut j (by omega) hj
    exact Or.inr ⟨Nat.findGreatest (off u v s) A,Nat.findGreatest_spec (cap hi) hi,
      fun j gt hj => (not_lt_of_ge (Nat.le_findGreatest (cap hj) hj)) gt⟩

private theorem iter {u v : World} (du : law u) (dv : law v)
    (center : ∀ s, u (s,0)=v (s,0)) (s : Int) (h : Nat) :
    (empty u v s → empty u v (s+h)) ∧
    (∀ r, edge u v s r → edge u v (s+h) (r+h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    push_cast
    rw [←Int.add_assoc]
    exact ⟨fun e => clear du dv center (ih.1 e),fun r e=>front du dv (ih.2 r e)⟩

/-- If the two rows differ strictly east at relative time zero and see the
same center at every past time, there is a past cutoff beyond which each
individual ancestral slice has disagreements at arbitrarily large eastern sites. -/
theorem infinite_past {u v : World}
    (du : ∀ s x : Int, u (s+1,x)=rule (u (s,x-1)) (u (s,x)) (u (s,x+1)))
    (dv : ∀ s x : Int, v (s+1,x)=rule (v (s,x-1)) (v (s,x)) (v (s,x+1)))
    (center : ∀ s, u (s,0)=v (s,0)) (different : ∃ q, off u v 0 q) :
    ∃ H : Nat, ∀ h≥H, ∀ A, ∃ j≥A, off u v (-(h:Int)) j := by
  classical
  by_cases unbounded : ∀ A, ∃ j≥A, off u v 0 j
  · refine ⟨0,fun h _ => ?_⟩
    by_contra no
    have propagate := iter du dv center (-(h:Int)) h
    simp only [neg_add_cancel] at propagate
    rcases bounded no with e | ⟨r,hr⟩
    · obtain ⟨q,hq⟩ := different
      exact propagate.1 e q hq
    · obtain ⟨j,hj,bad⟩ := unbounded (r+h+1)
      exact (propagate.2 r hr).2 j (by omega) bad
  · rcases bounded unbounded with e | ⟨r,hr⟩
    · obtain ⟨q,hq⟩ := different
      exact False.elim (e q hq)
    · refine ⟨r+1,fun h hi => ?_⟩
      by_contra no
      have propagate := iter du dv center (-(h:Int)) h
      simp only [neg_add_cancel] at propagate
      rcases bounded no with old | ⟨a,old⟩
      · exact propagate.1 old r hr.1
      · exact hr.2 (a+h) (by omega) (propagate.2 a old).1

/-- If any relative-time row has a common eastern tail, one single tick
takes unbounded precursor discrepancies to a common eastern tail. -/
theorem first_merge {u v : World}
    (past : ∃ H : Nat, ∀ h≥H, ∀ A, ∃ j≥A, off u v (-(h:Int)) j)
    (some_tail : ∃ s : Int, ¬(∀ A, ∃ j≥A, off u v s j)) :
    ∃ t : Int, (∀ A, ∃ j≥A, off u v t j) ∧ ¬(∀ A, ∃ j≥A, off u v (t+1) j) := by
  classical
  obtain ⟨H,old⟩ := past
  obtain ⟨s,now⟩ := some_tail
  let h := max H ((-s).toNat+1)
  let base := -(h:Int)
  let closed (n : Nat) := ¬(∀ A, ∃ j≥A, off u v (base+n) j)
  have begins : ¬closed 0 := by simpa [closed,base] using old h (Nat.le_max_left ..)
  have le : base≤s := by dsimp [base,h]; omega
  have finishes : ∃ n, closed n := by
    use (s-base).toNat
    simpa [closed,Int.toNat_of_nonneg (show 0≤s-base by omega)] using now
  have ends := Nat.find_spec finishes
  have good : 0<Nat.find finishes := by
    by_contra! zero
    have eq : Nat.find finishes=0 := by omega
    exact begins (eq ▸ ends)
  let k := Nat.find finishes-1
  have prev := Nat.find_min finishes (show k<Nat.find finishes by dsimp [k]; omega)
  refine ⟨base+(k:Nat),Classical.not_not.mp prev,?_⟩
  have after_ : base+(k:Nat)+1=base+(Nat.find finishes:Nat) := by dsimp [k]; omega
  rw [after_]
  exact ends

theorem same_phase_center {N P : Nat} (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    {u v : World} (hu : Sampled N P u) (hv : Sampled N P v) (s : Int) :
    u (s,0)=v (s,0) := by
  obtain ⟨pu,fu⟩ := LimitPair.center pos per hu
  obtain ⟨pv,fv⟩ := LimitPair.center pos per hv
  have shift (n : Nat) (z : Int) : u (z+n*P,0)=u (z,0) ∧ v (z+n*P,0)=v (z,0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : z+(n+1:Nat)*P=(z+n*P)+(P:Int) := by push_cast; ring
      rw [show ((n.succ:Nat):Int)=(n+1:Nat) by rfl,e,pu,pv]
      exact ih
  let n := (-s).toNat
  have cap := Nat.le_mul_of_pos_right n pos
  have hz : 0≤s+((n*P:Nat):Int) := by dsimp [n] at *; omega
  have eq := (fu (s+((n*P:Nat):Int)).toNat).trans (fv _).symm
  rw [Int.toNat_of_nonneg hz] at eq
  have h := shift n s
  push_cast at eq
  exact h.1.symm.trans (eq.trans h.2)

/-- Every specific co-recurrent candidate supplies genuine sampled worlds
with infinite eastern discrepancy in every sufficiently remote past slice. -/
theorem candidate_ancestors {N P : Nat} (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0)
    (u v : ReservoirCount.Word (4*P)) (member : (u,v)∈PairTree.candidates P)
    (together : LiftedFork.Together N P (4*P) u v) :
    ∃ U V : World, Sampled N P U ∧ Sampled N P V ∧
      (∀ j : Fin (4*P), U (0,(j.val+1:Nat))=u j ∧ V (0,(j.val+1:Nat))=v j) ∧
      ∃ H : Nat, ∀ h≥H, ∀ A, ∃ j≥A, off U V (-(h:Int)) j := by
  obtain ⟨hu,hv⟩ := (PairTree.together_iff ..).1 together
  obtain ⟨U,ru,eu⟩ := LimitPair.lift u hu
  obtain ⟨V,rv,ev⟩ := LimitPair.lift v hv
  have ne := ((PairTree.mem_candidates ..).1 member).1
  obtain ⟨j,hj⟩ : ∃ j, u j≠v j := by by_contra! eq; exact ne (funext eq)
  exact ⟨U,V,ru,rv,fun k=>⟨eu k,ev k⟩,infinite_past (LimitPair.dynamics pos ru)
    (LimitPair.dynamics pos rv) (same_phase_center pos per ru rv) ⟨j.val,by unfold off; rw [eu j,ev j]; exact hj⟩⟩

end Rule30Submission.PastDiscrepancy
