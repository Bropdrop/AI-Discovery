import R030

namespace Rule30Submission.ControlBonds
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.Capacity

private theorem allowed (u : Row) (x : Int) : Allowed (fun t=>bond u t x) := by
  intro t h
  have ⟨l,r⟩:=Bool.and_eq_true_iff.mp h
  change (_ && rule (evol u t (x+1-1)) (evol u t (x+1)) (evol u t (x+1+1)))=false
  simp only [show x+1-1=x by omega,l,r,rule,Bool.true_or,Bool.xor_self,Bool.and_false]

/-- At an even lag, in each P+1 successive comparisons a fixed genuine bond
    agrees at least once. While two legal traces are complementary they must
    both alternate, which is inconsistent with an even lag of that length. -/
theorem agreement (u : Row) (x : Int) (T k : Nat) :
    ∃ j≤2*k,bond u (T+j+2*k) x=bond u (T+j) x := by
  let b:=fun t=>bond u t x
  have law:=allowed u x
  change Allowed b at law
  by_contra! diff
  have step (j : Nat) (hj : j<2*k) : b (T+j+1)= !(b (T+j)) := by
    have a : b (T+j+2*k)≠b (T+j) := diff j (by omega)
    have c : b (T+j+1+2*k)≠b (T+j+1) :=
      (by simpa only [Nat.add_assoc] using diff (j+1) (by omega))
    have pre:=law (T+j)
    have post:=law (T+j+2*k)
    rw [show T+j+2*k+1=T+j+1+2*k by omega] at post
    exact (by decide : ∀ l m r s : Bool, r≠l → s≠m → (l=true → m=false) →
      (r=true → s=false) → m= !l) _ _ _ _ a c pre post
  have aligned (i : Nat) (hi : i≤k) : b (T+2*i)=b T := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show T+2*(i+1)=T+(2*i+1)+1 by omega,step _ (by omega),
        show T+(2*i+1)=T+2*i+1 by omega,step _ (by omega),Bool.not_not,ih (by omega)]
  have bad : b (T+2*k)≠b T := by simpa only [Nat.add_zero] using diff 0 (by omega)
  exact bad (aligned k le_rfl)

private def exemplar (k t : Nat) := decide (t%(2*k+1)%2=1)

private theorem shift_mod (t a m : Nat) : (t+a)%m=(t%m+a)%m := by
  exact (Nat.mod_add_mod ..).symm

private theorem permitted (k : Nat) : Allowed (exemplar k) := by
  intro t h
  have odd:=of_decide_eq_true h
  change t%(2*k+1)%2=1 at odd
  have cap:=Nat.mod_lt t (by omega : 0<2*k+1)
  change decide ((t+1)%(2*k+1)%2=1)=false
  rw [shift_mod t 1 (2*k+1),Nat.mod_eq_of_lt (by omega : t%(2*k+1)+1<2*k+1)]
  exact decide_eq_false (by omega)

private theorem extremal (k t : Nat) :
    xor (exemplar k (t+2*k)) (exemplar k t) = decide (t%(2*k+1)≠0) := by
  unfold exemplar
  have cap:=Nat.mod_lt t (by omega : 0<2*k+1)
  rw [shift_mod t (2*k)]
  by_cases zero : t%(2*k+1)=0
  · rw [zero,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 2*k<2*k+1)]
    simp
  · have eqn : t%(2*k+1)+2*k=(2*k+1)+(t%(2*k+1)-1) := by omega
    rw [eqn,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : t%(2*k+1)-1<2*k+1)]
    by_cases odd : t%(2*k+1)%2=1
    · rw [decide_eq_false (by omega),decide_eq_true odd,decide_eq_true zero]; rfl
    · rw [decide_eq_true (by omega),decide_eq_false odd,decide_eq_true zero]; rfl

/-- The spacing P+1 is optimal as a bound on a single quadratic bond.
    One genuine unrestricted orbit attains exactly that spacing forever.
    The finite-prefix realization also permits a bounded seed at each horizon. -/
theorem sharp (k : Nat) :
    ∃ u : Row, ∀ t, xor (bond u (t+2*k) 0) (bond u t 0)=decide (t%(2*k+1)≠0) := by
  obtain ⟨u,h⟩:=(bond_language _).2 (permitted k)
  exact ⟨u,fun t=>by rw [h,h,extremal]⟩

theorem sharp_finite (k H : Nat) :
    ∃ u : Row, Rule30Submission.CounterLift.Bounded u ∧
      ∀ t≤H, xor (bond u (t+2*k) 0) (bond u t 0)=decide (t%(2*k+1)≠0) := by
  obtain ⟨u,ext,spec⟩:=finite_language _ (permitted k) (H+2*k) (fun _=>false)
  refine ⟨u,⟨H+2*k+1,fun x out=>ext x (by omega)⟩,?_⟩
  intro t ht
  rw [spec _ (by omega),spec _ (by omega),extremal]

end Rule30Submission.ControlBonds
