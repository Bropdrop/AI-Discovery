import Coupled
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.Compact

namespace Rule30Submission.ConeLimit
open _root_.Filter Topology Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.ReservoirCount Coupled

private def phase {P : Nat} (pos : 0<P) (t : Int) : Fin P :=
  ⟨(t%P).toNat,by
    have := Int.emod_lt_of_pos t (b:=(P:Int)) (by omega)
    have := Int.emod_nonneg t (b:=(P:Int)) (by omega)
    omega⟩

/-- Whole spatial rows at all integer times, the center in a specified phase,
and the observed eastern word at time zero. The west may have infinite support. -/
def Entire {P K : Nat} (pos : 0<P) (c : Word P) (w : Word K) (u : LimitPair.World) : Prop :=
  (∀ t x : Int,u (t+1,x)=rule (u (t,x-1)) (u (t,x)) (u (t,x+1))) ∧
  (∀ t : Int,u (t,0)=c (phase pos t)) ∧
  (∀ j : Fin K,u (0,((j.val+1:Nat):Int))=w j)

/-- Left-permutive realization supplies the entire future center clock.
During the already observed interval its positive sites coincide with those
of the original witness, since the two histories have the same drive. -/
private theorem prolong {P K : Nat} (pos : 0<P) (c : Word P) (w : Word K) (H : Nat)
    (ok : Accepts pos H c w) :
    ∃ x : Int→Bool, (∀ t : Nat,evol x t 0=c ⟨t%P,Nat.mod_lt _ pos⟩) ∧ Reads x H w := by
  obtain ⟨v,clock,word⟩ := (accepts_iff pos H c w).mp ok
  let drive (t : Nat) := c ⟨t%P,Nat.mod_lt _ pos⟩
  let x := conf v drive
  have fixed := realize v drive
  have east (t : Nat) (small : t≤H) (i : Int) (positive : 0≤ i) : evol x t i=evol v t i := by
    induction t generalizing i with
    | zero =>
      by_cases z : i=0
      · subst i
        exact (fixed.2 0).trans (clock ⟨0,by omega⟩).symm
      · exact fixed.1 i (by omega)
    | succ t ih =>
      by_cases z : i=0
      · subst i
        exact (fixed.2 (t+1)).trans (clock ⟨t+1,by omega⟩).symm
      · rw [evol,evol,ih (by omega) (i-1) (by omega),ih (by omega) i positive,
          ih (by omega) (i+1) (by omega)]
  exact ⟨x,fixed.2,fun j=>(east H le_rfl _ (by omega)).trans (word j)⟩

private theorem individual {P K : Nat} (pos : 0<P) (c : Word P) (w : Word K)
    (high : ∀ B, ∃ m≥B, Accepts pos (m*P) c w) :
    ∃ u, Entire pos c w u := by
  classical
  choose m late ok using high
  choose x clock word using fun n=>prolong pos c w (m n*P) (ok n)
  let X (n : Nat) : LimitPair.World :=
    fun q=>evol (x n) (((m n*P:Nat):Int)+q.1).toNat q.2
  obtain ⟨u,φ,strict,conv⟩ := CompactSpace.tendsto_subseq X
  have finitePatch (E : Finset (Int×Int)) (B : Nat) :
      ∃ n≥B, ∀ q∈E,X n q=u q := by
    have each (q : Int×Int) : ∀ᶠ a in atTop, X (φ a) q=u q := by
      have qlim := tendsto_pi_nhds.mp conv q
      rw [nhds_discrete Bool] at qlim
      exact tendsto_pure.mp qlim
    have patch := (eventually_all_finset E).mpr (fun q _=>each q)
    obtain ⟨a,large,all_⟩:=((eventually_ge_atTop B).and patch).exists
    exact ⟨φ a,large.trans (strict.id_le a),all_⟩
  have age (n : Nat) : n ≤ m n*P := (late n).trans (Nat.le_mul_of_pos_right _ pos)
  refine ⟨u,?_,?_,?_⟩
  · intro t j
    obtain ⟨n,large,eq⟩:=finitePatch {(t+1,j),(t,j-1),(t,j),(t,j+1)} ((-t).toNat+1)
    have enough:=age n
    rw [←eq (t+1,j) (by simp),←eq (t,j-1) (by simp),←eq (t,j) (by simp),
      ←eq (t,j+1) (by simp)]
    simp only [X]
    rw [show (((m n*P:Nat):Int)+(t+1)).toNat = (((m n*P:Nat):Int)+t).toNat+1 by omega]
    rfl
  · intro t
    obtain ⟨n,large,eq⟩:=finitePatch {(t,0)} ((-t).toNat+1)
    have enough:=age n
    rw [←eq (t,0) (by simp)]
    change evol (x n) (((m n*P:Nat):Int)+t).toNat 0 = _
    rw [clock]
    apply congrArg c
    apply Fin.ext
    change (((m n*P:Nat):Int)+t).toNat%P=(t%(P:Int)).toNat
    have rem := Int.toNat_emod (x:=((m n*P:Nat):Int)+t) (y:=(P:Int)) (by omega) (by omega)
    rw [Int.toNat_natCast] at rem
    rw [←rem,Nat.cast_mul,Int.add_comm,Int.add_mul_emod_self_right]
  · intro j
    obtain ⟨n,_,eq⟩:=finitePatch {(0,((j.val+1:Nat):Int))} 0
    rw [←eq (0,((j.val+1:Nat):Int)) (by simp)]
    simpa only [X,Int.add_zero,Int.toNat_natCast] using word n j

private theorem shrink {P K : Nat} (pos : 0<P) (u v : Word K) {h H : Nat}
    (le : h≤H) (both : Joint P H pos u v) : Joint P h pos u v := by
  obtain ⟨c,cu,cv⟩:=both
  let c' : Word P := fun j=>c ⟨(H-h+j.val)%P,Nat.mod_lt _ pos⟩
  have one (w : Word K) (a : Accepts pos H c w) : Accepts pos h c' w := by
    obtain ⟨x,clock,word⟩:=(accepts_iff pos H c w).mp a
    refine (accepts_iff pos h c' w).mpr ⟨evol x (H-h),?_,?_⟩
    · intro t
      rw [←CounterLift.shift]
      have small : H-h+t.val<H+1 := by omega
      have r:=clock ⟨H-h+t.val,small⟩
      simpa only [c',Nat.add_mod_mod] using r
    · intro j
      rw [←CounterLift.shift,show H-h+h=H by omega]
      exact word j
  exact ⟨c',one u cu,one v cv⟩

private theorem restrictWorld {P K : Nat} (pos : 0<P) (c : Word P) (H : Nat) (w : Word K)
    (U : LimitPair.World) (world : Entire pos c w U) :
    Accepts pos H (fun a=>c (phase pos (-(H:Int)+(a.val:Int)))) w := by
  let x (j : Int) := U (-(H:Int),j)
  have trace (s : Nat) (j : Int) : evol x s j=U (-(H:Int)+(s:Int),j) := by
    induction s generalizing j with
    | zero => simp [x,evol]
    | succ s ih => rw [evol,ih,ih,ih,Nat.cast_succ,←Int.add_assoc,world.1]
  refine (accepts_iff ..).mpr ⟨x,?_,?_⟩
  · intro s
    rw [trace,world.2.1]
    apply congrArg c
    apply Fin.ext
    simp only [phase,Int.natCast_emod,Int.add_emod_emod]
  · intro j; rw [trace,show -(H:Int)+(H:Int)=0 by omega,world.2.2]

/-- Unbounded synchronized finite cones, allowing clocks to vary and the
two cone witnesses to vary independently at each depth, are exactly
equivalent to two unrestricted entire spacetime histories with a common
P-periodic center and the two prescribed eastern words at time zero. -/
theorem unbounded_iff {P K : Nat} (pos : 0<P) (u v : Word K) :
    (∀ B, ∃ H≥B, Joint P H pos u v) ↔
      ∃ c : Word P, ∃ U V : LimitPair.World, Entire pos c u U ∧ Entire pos c v V := by
  classical
  constructor
  · intro arbitrarily
    have atDepth (h : Nat) : Joint P h pos u v := by
      obtain ⟨H,large,both⟩:=arbitrarily h
      exact shrink pos u v large both
    choose c cu cv using fun n => atDepth (n*P)
    obtain ⟨d,many⟩ : ∃ d : Word P, ∀ B, ∃ n≥B, c n=d := by
      by_contra! miss
      choose cut no using miss
      let k:=Finset.univ.sup cut
      exact no (c k) k (Finset.le_sup (f:=cut) (Finset.mem_univ _)) rfl
    obtain ⟨U,hu⟩:=individual pos d u (fun B=>by
      obtain ⟨n,late,e⟩:=many B; exact ⟨n,late,e ▸ cu n⟩)
    obtain ⟨V,hv⟩:=individual pos d v (fun B=>by
      obtain ⟨n,late,e⟩:=many B; exact ⟨n,late,e ▸ cv n⟩)
    exact ⟨d,U,V,hu,hv⟩
  · rintro ⟨c,U,V,hu,hv⟩ B
    exact ⟨B,le_rfl,_,restrictWorld pos c B u U hu,restrictWorld pos c B v V hv⟩

end Rule30Submission.ConeLimit
