import R036
import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30Ether

namespace Rule30Submission.JointAncestry
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Ether
/-- The official wall table's first phase-one state, called wsA in
Rule30EtherWallWitness. Read it from the pinned table itself. -/
def wallA : List Bool := (wallStates.getD 26 (0,[])).2

private theorem wallA_mem : (1%4,wallA) ∈ wallStates := by decide

private theorem alternating (t : Nat) : ether 3 (t+1)=decide (t%2=0) := by
  have tab : ∀ i : Fin 4,ether 3 (i.val+1)=decide (i.val%2=0) := by decide
  rw [ether_congr (φ' := t%4+1) rfl (by omega),show t%2=t%4%2 by omega]
  exact tab ⟨t%4,by omega⟩

/-- Once the alternating drive and an admitted phase-one eastern trap are present, every
earlier column is forced onto the ether at every subsequent time. -/
theorem trapped_west (v : Int → Bool) (T k : Nat) (w : List Bool)
    (deep : 1≤k) (cut : (3+k)%7=2) (size : w.length=13) (admitted : (1%4,w) ∈ wallStates)
    (drive : ∀ t, evol v (T+t) 0 = ether 3 (t+1))
    (collar : ∀ p : Nat, 1 ≤ p → p ≤ k+13 → evol v T (p : Int) = config 3 1 k w p)
    (d t : Nat) : evol v (T+t) (-(d:Int)) = ether (3+6*d) (t+1) := by
  let F (s p : Nat) := evol v (T+s) (p:Int)
  have legal : IsR30 F := by
    intro s p
    dsimp only [F, Nat.cast_add, Nat.cast_one]
    rw [show T+(s+1)=T+s+1 by omega, evol]
    congr 2; omega
  have trap := trap_invariant legal 3 1 k 0 cut (fun s _ => drive s)
  have wall : rowOf F 0 k 13 = w := by
    unfold rowOf
    rw [←size]
    conv => rhs; rw [←seg_getD_self w]
    apply seg_congr
    intro i cap
    dsimp only [F,Nat.add_zero]
    rw [collar _ (by omega) (by omega)]
    unfold config
    rw [ite_eq_right (by omega),ite_eq_left ⟨by omega,by omega⟩]
    congr 1
    omega
  have bound := trap (fun p hp hp' => by
    dsimp [F]; rw [collar _ hp (by omega)]; simp [config,hp,hp']) (by rw [wall]; exact admitted)
  have pair (k s : Nat) :
      evol v (T+s) (-(k:Int))=ether (3+6*k) (s+1) ∧
      evol v (T+s) (-(k:Int)+1)=ether (4+6*k) (s+1) := by
    induction k generalizing s with
    | zero =>
      refine ⟨by simpa using drive s, ?_⟩
      simpa [F] using (bound s).1 1 deep
    | succ k ih =>
      obtain ⟨zc,ze⟩ := ih s
      have zl := (ih (s+1)).1
      constructor
      · rw [show -((k+1:Nat):Int) = -(k:Int)-1 by omega, Rule30FiniteConfigs.evol_left]
        rw [←Nat.add_assoc T s 1] at zl
        rw [zl,zc,ze,ether_rule]
        change xor (xor (ether (3+6*k+6) (s+1)) _) _ = _
        rw [show ether (3+6*k+1) (s+1) = ether (4+6*k) (s+1) from ether_congr (by omega) rfl,
          xor_xor_cancel]
        apply ether_congr (by omega) rfl
      · rw [show -((k+1:Nat):Int)+1 = -(k:Int) by omega, zc]
        exact ether_congr (by omega) rfl
  exact (pair d t).1

/-- A nonzero later cell has a black birth ancestor inside its causal cone. -/
private theorem ancestor (v : Int → Bool) (t : Nat) (x : Int)
    (h : evol v t x=true) : ∃ y : Int, x-t≤y ∧ y≤x+t ∧ v y=true := by
  induction t generalizing x with
  | zero => exact ⟨x,by omega,by omega,h⟩
  | succ t ih =>
    have p : evol v t (x-1)=true ∨ evol v t x=true ∨ evol v t (x+1)=true := by
      by_contra! q
      simp only [Bool.not_eq_true] at q
      rw [evol,q.1,q.2.1,q.2.2] at h
      contradiction
    rcases p with p|p|p <;> obtain ⟨y,l,r,b⟩ := ih _ p <;> exact ⟨y,by omega,by omega,b⟩

/-- An arbitrary genuine singleton prefix, including the entire initially white
east, can precede a perpetual alternating center. This holds for an unrestricted
initial configuration whose hidden western blacks have an explicit gap bound.
The restart age n+20 includes nineteen programmable driver ticks. -/
theorem delayed_control (n : Nat) : ∃ v : Int → Bool,
    (∀ x, -(n:Int)≤x → v x=seed x) ∧
    (∀ (t : Nat) (x : Int), (t:Int)-n≤x → evol v t x=cell t x) ∧
    (∀ t, evol v (n+20+t) 0=decide (t%2=0)) ∧
    (∀ d t : Nat, evol v (n+20+t) (-(d:Int))=ether (3+6*d) (t+1)) ∧
    (∀ z : Nat, ∃ y : Int, -(7*(z:Int))-(n+20)≤y ∧ y≤ -(7*(z:Int))+(n+20) ∧ v y=true) := by
  let cs := fun t => cell t 0
  obtain ⟨a,lead,drive,collar⟩ := Preload.steer_before (n+1) 19 (n+20) (by omega)
    cs (fun t=>ether 3 (t+1)) (fun i=>config 3 1 6 wallA (i.val+1))
  let v := conf Preload.blank a
  have rr := realize Preload.blank a
  have west := trapped_west v (n+20) 6 wallA (by decide) (by decide) (by decide) wallA_mem (fun t => (rr.2 _).trans (drive t))
  have full : ∀ d t : Nat, evol v (n+20+t) (-(d:Int)) = ether (3+6*d) (t+1) := by
    apply west
    intro p hp hl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
    rw [show v=conf Preload.blank a from rfl,evol_conf,ite_eq_left (by omega)]
    exact collar ⟨k,by omega⟩
  have hs : seed = conf Preload.blank cs := by
    apply unique
    · intro x hx; rw [(realize Preload.blank cs).1 x hx]; simp [Preload.blank,seed,show x≠0 by omega]
    · intro t; rw [(realize Preload.blank cs).2,evol_seed]
  have close (p : Int) (hp : -(n:Int) ≤ p) : v p=seed p := by
    by_cases pos : 1≤p
    · rw [show v=conf Preload.blank a from rfl,rr.1 p pos]; simp [Preload.blank,seed,show p≠0 by omega]
    · change conf Preload.blank a p = seed p
      rw [congrFun hs p]
      simp only [conf,ite_eq_right pos]
      exact lc_congr _ _ _ (fun s h => lead s (by omega))
  refine ⟨v,close,?_,?_,full,?_⟩
  · intro t x hp
    rw [←evol_seed]
    apply CounterLift.light
    exact fun z lo _=>close z (by omega)
  · intro t
    exact ((rr.2 _).trans (drive t)).trans (alternating t)
  · intro z
    have live := full (7*z) 0
    have h : ether (3+6*(7*z)) (0+1) = true :=
      (ether_congr (j' := 3) (by omega) rfl).trans (by decide)
    have a' := ancestor _ _ _ (live.trans h)
    simpa using a'

private theorem depth_bit (d : Nat) : ether (3+6*d) 1=decide (d%7<3) := by
  rw [ether_congr (j' := 3+6*(d%7)) (by omega) rfl]
  have tab : ∀ z : Fin 7,ether (3+6*z.val) 1=decide (z.val<3) := by decide
  exact tab ⟨d%7,by omega⟩

/-- For the actual singleton, seeing any phase-one ether-and-wall collar at age T
forces a stationary center discrepancy with the alternating drive within T+1
further ticks. This uses only a finite proposed center window. -/
theorem singleton_escape (T k : Nat) (w : List Bool)
    (deep : 1≤k) (cut : (3+k)%7=2) (size : w.length=13) (admitted : (1%4,w) ∈ wallStates)
    (collar : ∀ p : Nat, 1≤p → p≤k+13 → cell T (p:Int)=config 3 1 k w p) :
    ∃ s≤T+1, cell (T+s) 0 ≠ decide (s%2=0) := by
  by_contra! quiet
  let R := cell T
  let a := fun s => ether 3 (s+1)
  let c := fun s => evol R s 0
  have shift (s : Nat) (x : Int) : evol R s x=cell (T+s) x := by
    rw [show R=evol seed T from funext (fun j=>(evol_seed T j).symm),←CounterLift.shift,evol_seed]
  have actual : R=conf R c := unique (fun p hp=>((realize R c).1 p hp).symm)
    (fun t=>((realize R c).2 t).symm)
  have agree (s : Nat) (cap : s≤T+1) : c s=a s := by
    change evol R s 0=ether 3 (s+1)
    rw [shift,quiet s cap,alternating]
  have force (d : Nat) (cap : d≤T+1) : cell T (-(d:Int))=decide (d%7<3) := by
    have trap := trapped_west (conf R a) 0 k w deep cut size admitted (fun t=>by simpa [a] using (realize R a).2 t)
      (fun p hp hl=>((realize R a).1 _ (by omega)).trans (collar p hp hl)) d 0
    have same : conf R c (-(d:Int))=conf R a (-(d:Int)) := by
      simp only [conf,ite_eq_right (by omega : ¬(1≤ -(d:Int))),neg_neg,Int.toNat_natCast]
      exact lc_congr _ _ _ (fun s hs=>agree s (by omega))
    exact (congrFun actual _).trans (same.trans (trap.trans (depth_bit d)))
  by_cases low : T%7≤1
  · have bad:=force (T+1) le_rfl
    rw [cell_eq_false_of_lt _ _ (by omega),decide_eq_true (by omega)] at bad
    contradiction
  by_cases mid : T%7=2
  · obtain ⟨k,eq⟩ : ∃ k,T=k+2 := ⟨T-2,by omega⟩
    subst T
    have bad:=force k (by omega)
    have known:=Rule30CenterRuns.D_two k
    change cell (k+2) (2-((k+2:Nat):Int))=false at known
    rw [show 2-((k+2:Nat):Int)= -(k:Int) by omega] at known
    rw [known,decide_eq_true (by omega)] at bad
    contradiction
  · have bad:=force T (by omega)
    rw [cell_left_edge,decide_eq_false (by omega)] at bad
    contradiction

end Rule30Submission.JointAncestry
