import GraphBase
import Ruliology.CellularAutomata.Rule30Jen

namespace Rule30Submission.GraphLock

noncomputable def marker (t : Nat) : Bool := by
  classical exact decide (∃ k : Nat, t=4^k)

/-- The powers-of-four indicator used to choose between distinguishable loops. -/
private theorem unclocked : ¬EP marker := by
  classical
  rintro ⟨T,P,pos,per⟩
  let k:=T+P
  have high : k<4^k := (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by decide : 2≤4) k)
  have lit : marker (4^k)=true := by
    exact decide_eq_true (show ∃ j : Nat, 4^k=4^j from ⟨k,rfl⟩)
  have late : T≤4^k := by dsimp [k] at *; omega
  have also := (per (4^k) late).trans lit
  obtain ⟨j,same⟩ := of_decide_eq_true (show decide (∃j : Nat,4^k+P=4^j)=true from also)
  by_cases below : j≤k
  · have := Nat.pow_le_pow_right (n:=4) (by decide) below; omega
  · have larger:=Nat.pow_le_pow_right (n:=4) (by decide) (show k+1≤j by omega)
    rw [Nat.pow_succ] at larger
    dsimp [k] at high same larger; omega

/-- Two equal-length loops that disagree at a source-label offset can
encode the powers-of-four indicator along one infinite path. Finiteness
of the graph is not needed in this direction. -/
theorem necessary {V : Type} (edge : V→V→Prop) (label : V→Bool) : Lock edge label → Agree edge label := by
  intro lock x n a b ha hb i hi
  by_contra distinct
  have pos : 0<n := by omega
  let block (j s : Nat) := if marker j then a s else b s
  have start (j : Nat) : block j 0=x := by dsimp [block]; split <;> first | exact ha.1 | exact hb.1
  have stop (j : Nat) : block j n=x := by dsimp [block]; split <;> first | exact ha.2.1 | exact hb.2.1
  have advance (j s : Nat) (hs : s<n) : edge (block j s) (block j (s+1)) := by
    cases h : marker j <;> simp only [block,h] <;> first | exact ha.2.2 s hs | exact hb.2.2 s hs
  let path (t : Nat):= block (t/n) (t%n)
  have read (j s : Nat) (hs : s<n) : path (n*j+s)=block j s := by
    simp only [path,Nat.mul_add_div pos,Nat.div_eq_of_lt hs,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]
  have legal (t : Nat) : edge (path t) (path (t+1)) := by
    let j:=t/n
    let s:=t%n
    have dt : n*j+s=t := Nat.div_add_mod t n
    have small : s<n := Nat.mod_lt t pos
    rw [←dt,read j s small]
    by_cases inside : s+1<n
    · rw [Nat.add_assoc,read j _ inside]
      exact advance _ _ small
    · have last_ : s+1=n := by omega
      rw [show n*j+s+1=n*(j+1)+0 by rw [Nat.mul_succ];omega,read (j+1) 0 pos,start]
      have h:=advance j s small
      rwa [last_,stop] at h
  obtain ⟨T,P,pp,per⟩ := lock path legal
  apply unclocked
  refine ⟨T,P,pp,fun j hj=>?_⟩
  have enough : T≤n*j+i := by have :=Nat.le_mul_of_pos_left j pos; omega
  have e:=Ruliology.CellularAutomata.Rule30Jen.periodic_mul (f:=fun i=>label (path i)) (T:=T) (P:=P) per n (n*j+i) enough
  change label (path (n*j+i+n*P))=label (path (n*j+i)) at e
  rw [show n*j+i+n*P=n*(j+P)+i by rw [Nat.mul_add];omega,read _ _ hi,read _ _ hi] at e
  cases first : marker (j+P) <;> cases second : marker j <;> simp_all [block]

end Rule30Submission.GraphLock
