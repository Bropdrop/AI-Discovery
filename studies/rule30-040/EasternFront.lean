import Ruliology.CellularAutomata.Rule30Jen
import Mathlib.Tactic

namespace Rule30Submission.EasternFront
open Ruliology.CellularAutomata Rule30Jen

abbrev Half := Nat→Nat→Bool
def Step (u : Half) := ∀ t j,u (t+1) (j+1)=rule (u t j) (u t (j+1)) (u t (j+2))
def mask (u : Half) (t : Nat) := u t 0 || u t 1
def First (u v : Half) (t d : Nat) :=
  0<d ∧ (∀ j,j<d → u t j=v t j) ∧ u t d≠v t d

/-- The cell immediately east of the white member of the first mismatching pair. -/
def outer (u v : Half) (t d : Nat) := if u t d then v t (d+1) else u t (d+1)

/-- Proven charge against maximal inward propagation. Both black gates
make the first difference retreat, costing at least two ticks. -/
def charge (u v : Half) (t d : Nat) : Nat :=
  if u t (d-1) then (if outer u v t d then 2 else 1) else 0

private theorem front_site {u v : Half} (hu : Step u) (hv : Step v) (t j : Nat)
    (first : First u v t (j+1)) :
    (u (t+1) (j+1)≠v (t+1) (j+1)) ↔ outer u v t (j+1)=false := by
  rw [hu,hv,first.2.1 j (by omega)]
  have ne:=first.2.2
  change (rule _ _ _ ≠ rule _ _ _) ↔ (if u t (j+1) then v t (j+2) else u t (j+2))=false
  exact (show ∀ a b c e f : Bool,b≠e → ((rule a b c≠rule a e f) ↔ (if b then f else c)=false) by decide)
    _ _ _ _ _ ne

private theorem near_site {u v : Half} (hu : Step u) (hv : Step v) (t j : Nat)
    (first : First u v t (j+2)) :
    (u (t+1) (j+1)≠v (t+1) (j+1)) ↔ u t (j+1)=false := by
  rw [hu,hv,←first.2.1 j (by omega),←first.2.1 (j+1) (by omega)]
  exact (show ∀a b c f : Bool,c≠f → ((rule a b c≠rule a b f) ↔ b=false) by decide) _ _ _ _ first.2.2

private theorem inside {u v : Half} (hu : Step u) (hv : Step v) (t d : Nat)
    (first : First u v t d) (clock : u (t+1) 0=v (t+1) 0) :
    ∀ j,j+1<d → u (t+1) j=v (t+1) j := by
  intro j h
  cases j with
  | zero => exact clock
  | succ j => rw [hu,hv,first.2.1 _ (by omega),first.2.1 _ (by omega),first.2.1 _ (by omega)]

/-- Conditional on a future eastern disagreement, the front moves one site
inward iff the preceding gate is white (at a positive site). A black gate and
white outer bit hold it still. Two black gates force a strict retreat. -/
theorem classify {u v : Half} (hu : Step u) (hv : Step v) {t d b : Nat}
    (old : First u v t d) (new_ : First u v (t+1) b) :
    (1<d → u t (d-1)=false → b=d-1) ∧
    (u t (d-1)=true → outer u v t d=false → b=d) ∧
    (u t (d-1)=true → outer u v t d=true → d<b) ∧
    d+charge u v t d≤b+1 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show d≠0 from Nat.ne_of_gt old.1)
  have center:=new_.2.1 0 new_.1
  have ex : k≤b := by
    by_contra! small
    exact new_.2.2 (inside hu hv t (k+1) old center b (by omega))
  have near : 0<k → ((u (t+1) k≠v (t+1) k) ↔ u t k=false) := by
    intro pos
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact near_site hu hv t j old
  have far:=front_site hu hv t k old
  have black (on : u t k=true) : k<b := by
    by_contra! ub
    have link : b=k := by omega
    subst b
    have bit: u t k=false:=(near new_.1).mp new_.2.2
    rw [on] at bit;contradiction
  have light (pos : 0<k) (off : u t k=false) : b=k := by
    by_contra neq
    exact (near pos).mpr off (new_.2.1 k (by omega))
  have stay (on : u t k=true) (off : outer u v t (k+1)=false) : b=k+1 := by
    have :=black on
    by_contra neq
    exact far.mpr off (new_.2.1 _ (by omega))
  have retreat (on : u t k=true) (high : outer u v t (k+1)=true) : k+1<b := by
    have :=black on
    by_contra! low
    obtain rfl : b=k+1 := by omega
    have impossible := far.mp new_.2.2
    rw [high] at impossible;contradiction
  refine ⟨fun h b=>light (by omega) b,stay,retreat,?_⟩
  unfold charge
  change k+1+(if u t k then (if outer u v t (k+1) then 2 else 1) else 0)≤b+1
  cases on:u t k with
  | false => simp;omega
  | true => cases high:outer u v t (k+1) with
            | false => simp [stay on high]
            | true => have :=retreat on high; simp;omega

/-- A dark gate and dark outer bit erase this mismatch on both of its two
nearest possible next sites, even if the entire eastern discrepancy vanishes. -/
theorem double_cut {u v : Half} (hu : Step u) (hv : Step v) (t d : Nat)
    (old : First u v t d) (nextCenter : u (t+1) 0=v (t+1) 0)
    (dark : u t (d-1)=true) (further : outer u v t d=true) :
    ∀ j≤d,u (t+1) j=v (t+1) j := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt old.1)
  intro j hj
  by_cases under : j+1<k+1
  · exact inside hu hv t _ old nextCenter _ under
  by_cases last_ : j=k+1
  · subst j
    by_contra ne
    exact Bool.noConfusion (further.symm.trans ((front_site hu hv t k old).mp ne))
  have mid : j=k := by omega
  subst j
  cases k with
  | zero => exact nextCenter
  | succ k =>
    by_contra ne
    exact Bool.noConfusion (dark.symm.trans ((near_site hu hv t k old).mp ne))

private theorem persists {u v : Half} (hu : Step u) (hv : Step v) {t H : Nat} (bound : t≤H)
    (clock : ∀s≤H,u s 0=v s 0) (eq : ∀j,u t j=v t j) : ∀j,u H j=v H j := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le bound
  induction n with
  | zero => exact eq
  | succ n ih =>
    have prev:=ih (by omega) (fun s hs=>clock s (by omega))
    intro j
    cases j with
    | zero => exact clock _ le_rfl
    | succ j => rw [show t+(n+1)=t+n+1 by omega,hu,hv,prev,prev,prev]

/-- If the shared center sees a masked disagreement at H, both genuine east
halves had a first disagreement at every earlier age, and the initial distance
plus the sum of the one- and two-tick charges is at most H+1. -/
theorem budget {u v : Half} (hu : Step u) (hv : Step v) (H : Nat)
    (clock : ∀ t≤H,u t 0=v t 0) (split_ : mask u H≠mask v H) :
    ∃ d : Nat→Nat, (∀t≤H,First u v t (d t)) ∧ d H=1 ∧ u H 0=false ∧
      d 0 + (∑ t ∈ Finset.range H, charge u v t (d t)) ≤ H+1 := by
  classical
  have terminal : u H 0=false ∧ u H 1≠v H 1 := by
    unfold mask at split_
    rw [←clock H le_rfl] at split_
    cases b:u H 0 <;> simp_all
  have exists_ (t : Nat) (ht : t≤H) : ∃ j,u t j≠v t j := by
    by_contra! eq
    exact terminal.2 (persists hu hv ht clock eq 1)
  let d (t : Nat) := if h:t≤H then Nat.find (exists_ t h) else 0
  have some (t : Nat) (ht : t≤H) : First u v t (d t) := by
    dsimp [d];rw [dite_eq_left ht]
    have different:=Nat.find_spec (exists_ t ht)
    have common (j : Nat) (small:j<Nat.find (exists_ t ht)) : u t j=v t j := by
      by_contra ne;exact Nat.find_min (exists_ t ht) small ne
    refine ⟨?_,common,different⟩
    by_contra! notpos
    rw [show Nat.find (exists_ t ht)=0 by omega] at different
    exact different (clock t ht)
  have end_ : d H=1 := by
    have last_:=some H le_rfl
    have pos:=last_.1
    by_contra bad
    exact terminal.2 (last_.2.1 1 (by omega))
  have total (n : Nat) (hn : n≤H) :
      d 0 + ∑t∈Finset.range n,charge u v t (d t) ≤ d n+n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev:=ih (by omega)
      have cur:=(classify hu hv (some n (by omega)) (some (n+1) hn)).2.2.2
      rw [Finset.sum_range_succ];omega
  refine ⟨d,some,end_,terminal.1,?_⟩
  have last_:=total H le_rfl
  rw [end_] at last_
  omega

end Rule30Submission.EasternFront
