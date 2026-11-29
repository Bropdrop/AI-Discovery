import Ruliology.CellularAutomata.Rule30EtherTrap

namespace Rule30Submission.MixedObserver

open Ruliology.CellularAutomata Rule30Jen Rule30EtherTrap

/-- Arbitrary binary choices between two equal-length closed walks at the
    same vertex can be read at every offset on a single graph path. -/
theorem coding {V : Type} (E : V → V → Prop) (root : V) (loop : Bool → Nat → V)
    (L : Nat) (pos : 0<L) (start : ∀ b, loop b 0=root) (back : ∀ b, loop b L=root)
    (step : ∀ b r, r<L → E (loop b r) (loop b (r+1))) (choices : Nat → Bool) :
    ∃ path : Nat → V, path 0=root ∧ (∀ n, E (path n) (path (n+1))) ∧
      ∀ k r, r<L → path (k*L+r)=loop (choices k) r := by
  let path (n : Nat) := loop (choices (n/L)) (n%L)
  have readAt (k r : Nat) (hr : r<L) : path (k*L+r)=loop (choices k) r := by
    rw [show k*L+r=r+L*k by rw [Nat.mul_comm k L,Nat.add_comm]]
    simp [path,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]
  refine ⟨path,by simp [path,start],?_,readAt⟩
  intro n
  let k:=n/L
  let r:=n%L
  have re : k*L+r=n := by
    simpa [k,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n L
  have room : r<L := Nat.mod_lt _ pos
  rw [←re,readAt k r room]
  by_cases inside : r+1<L
  · rw [Nat.add_assoc,readAt k (r+1) inside]
    exact step _ _ room
  · have last : r+1=L := by omega
    rw [show k*L+r+1=(k+1)*L+0 by rw [Nat.succ_mul]; omega,readAt (k+1) 0 pos,start]
    have edge:=step (choices k) r room
    rwa [last,back] at edge

/-- Distinct Boolean labels at a common offset give a graph path with a
    non-eventually-periodic label sequence. This concerns the given graph;
    a relaxation's free inputs need not extend to a full Rule 30 history. -/
theorem mixed_paths {V : Type} (E : V → V → Prop) (label : V → Bool)
    (root : V) (loop : Bool → Nat → V) (L j : Nat) (hj : j<L)
    (start : ∀ b, loop b 0=root) (back : ∀ b, loop b L=root)
    (step : ∀ b r, r<L → E (loop b r) (loop b (r+1)))
    (contrast : label (loop false j) ≠ label (loop true j)) :
    ∃ path : Nat → V, path 0=root ∧ (∀ n, E (path n) (path (n+1))) ∧
      ¬ EventuallyPeriodic (fun n => label (path n)) := by
  have pos : 0<L := by omega
  obtain ⟨path,initial,steps,readAt⟩:=coding E root loop L pos start back step pat
  refine ⟨path,initial,steps,?_⟩
  rintro ⟨T,P,hP,per⟩
  change ∀ t, T≤t → label (path (t+P))=label (path t) at per
  have iter (n : Nat) (hn : T≤n) : ∀ k, label (path (n+k*P))=label (path n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,per (n+k*P) (by omega)]
      exact ih
  obtain ⟨k,large,fork⟩:=pat_not_eventually_periodic T P hP
  have bound : k≤k*L := Nat.le_mul_of_pos_right k pos
  have same:=iter (k*L+j) (by omega) L
  rw [show k*L+j+L*P=(k+P)*L+j by rw [Nat.add_mul,Nat.mul_comm L P]; omega,
    readAt (k+P) j hj,readAt k j hj] at same
  cases a : pat k <;> cases b : pat (k+P) <;> simp_all

end Rule30Submission.MixedObserver
