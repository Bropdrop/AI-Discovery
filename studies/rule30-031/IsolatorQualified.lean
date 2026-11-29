import IsolatorDegree
import IsolatorPivot

namespace Rule30Submission.IsolatorQualified
open Polynomial Rule30Submission.IsolatorTrace Rule30Submission.IsolatorDegree
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CounterLift Rule30Submission.Collision

private theorem unique (e f k j : Nat) (h : 2^e*(6*k+1)=2^f*(6*j+1)) : e=f ∧ k=j := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => simp at h; exact ⟨rfl,by omega⟩
    | succ f => rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h; omega
  | succ e ih =>
    cases f with
    | zero => rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h; omega
    | succ f =>
      simp only [pow_succ',Nat.mul_assoc,Nat.mul_right_inj (by decide : (2:Nat)≠0)] at h
      obtain ⟨he,hk⟩:=ih f h
      exact ⟨congrArg Nat.succ he,hk⟩

/-- The parametrization covers every positive width divisible by three. -/
theorem all_widths (d : Nat) (pos : 0<d) (mult : 3∣d) :
    ∃ e k : Nat,d=2^e*(6*k+3) := by
  obtain ⟨m,hm⟩:=mult
  obtain ⟨e,u,odd,eqn⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : m≠0)
  obtain ⟨k,hk⟩:=odd
  exact ⟨e,k,by rw [hm,eqn,hk]; ring⟩

theorem distinct (e f k j : Nat)
    (h : (rev (2^e*(6*k+3))).natDegree=(rev (2^f*(6*j+3))).natDegree) : e=f ∧ k=j := by
  rw [qualifying,qualifying] at h
  exact unique e f k j h

def Family (p : F[X]) := ∃ e k : Nat,p=rev (2^e*(6*k+3))

/-- Any choice of outputs on finitely many qualifying co-terminal rows can be
    realized, simultaneously, with a bounded western change outside the
    protected singleton prefix. The fixed terminal must leave all pivot ages
    outside the protected prefix. -/
theorem program (C T : Nat) (ps : Finset F[X]) (target : F[X]→F)
    (family : ∀ p∈ps, Family p) (room : ∀ p∈ps,p.natDegree+T<C) :
    ∃ v : Row, Bounded v ∧
      (∀ x : Int,x < -(C:Int) ∨ -(T:Int)≤x → v x=seed x) ∧
      (∀ t≤T,evol v t 0=cell t 0) ∧
      (∀ p∈ps,IsolatorTrace.eval p (fun t=>evol v t 0) C=target p) := by
  apply IsolatorPivot.finite_west _ _ _ _ _ _ room
  · intro p hp h
    obtain ⟨e,k,he⟩:=family p hp
    have v := qualifying e k
    rw [←he,h,natDegree_zero] at v
    have a:= Nat.two_pow_pos e
    have b:= Nat.mul_pos a (by omega : 0<6*k+1)
    omega
  · intro p hp q hq eqn
    obtain ⟨e,k,rfl⟩:=family p hp
    obtain ⟨f,j,rfl⟩:=family q hq
    obtain ⟨rfl,rfl⟩:=distinct e f k j eqn
    rfl

end Rule30Submission.IsolatorQualified
