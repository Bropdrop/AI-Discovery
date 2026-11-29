import RichReturn
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.Compact

namespace Rule30Submission.LimitPair
open _root_.Filter Topology Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.ReservoirCount

abbrev World := Int × Int → Bool

/-- Actual singleton spacetime about phase sample n. The truncation at age
zero affects no fixed negative offset once n is sufficiently large. -/
def sample (N P n : Nat) (q : Int × Int) : Bool :=
  cell (((N+n*P:Nat):Int)+q.1).toNat q.2

/-- A single strictly increasing sequence of actual phase samples converges
simultaneously at all integer time and space offsets. -/
def Sampled (N P : Nat) (u : World) : Prop := ∃ f : Nat → Nat, StrictMono f ∧
  ∀ q, ∀ᶠ a in atTop, sample N P (f a) q = u q

/-- Every finite spacetime patch of such a world appears verbatim on the
singleton at arbitrarily late samples of the same phase. -/
theorem patches {N P : Nat} {u : World} (h : Sampled N P u)
    (E : Finset (Int × Int)) (A : Nat) :
    ∃ n ≥ A, ∀ q ∈ E, sample N P n q = u q := by
  obtain ⟨f,strict,each⟩ := h
  have all_ := (eventually_all_finset E).mpr (fun q _ => each q)
  obtain ⟨a,late,match_⟩ := ((eventually_ge_atTop A).and all_).exists
  exact ⟨f a,late.trans (strict.id_le a),match_⟩

/-- Every finite prefix of the one infinite eastern ray at time zero recurs
on the same sampled phase of the original singleton. -/
theorem ray_prefix {N P : Nat} {u : World} (h : Sampled N P u) (k A : Nat) :
    ∃ n ≥ A, ∀ j : Fin k, RichReturn.word N P k n j = u (0,(j.val+1:Nat)) := by
  let site (j : Fin k) : Int × Int := (0,((j.val+1:Nat):Int))
  obtain ⟨n,high,all_⟩ := patches h (Finset.univ.image site) A
  refine ⟨n,high,?_⟩
  intro j
  have at_ := all_ (site j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)
  simpa only [site,sample,Int.add_zero,Int.toNat_natCast,RichReturn.word,ReservoirBranch.prefix] using at_

private theorem compact (X : Nat → World) (good : Nat → Prop)
    (cofinal : ∀ A, ∃ n ≥ A, good n) :
    ∃ u : World, ∃ f : Nat → Nat, StrictMono f ∧ (∀ a, good (f a)) ∧
      ∀ q, ∀ᶠ a in atTop, X (f a) q=u q := by
  classical
  choose pick large hit using cofinal
  let first (n : Nat) : Nat := Nat.rec (pick 0) (fun _ prev => pick (prev+1)) n
  have increasing : StrictMono first := strictMono_nat_of_lt_succ (fun n => by
    have h := large (first n+1)
    change first n < pick (first n+1); omega)
  have ok : ∀ n, good (first n) := by
    intro n; cases n with
    | zero => exact hit 0
    | succ n => exact hit (first n+1)
  obtain ⟨u,φ,grows,lim⟩ := CompactSpace.tendsto_subseq (fun i => X (first i))
  refine ⟨u,first ∘ φ,increasing.comp grows,fun a => ok (φ a),?_⟩
  intro q
  have atq := tendsto_pi_nhds.mp lim q
  rw [nhds_discrete Bool] at atq
  exact tendsto_pure.mp atq

/-- Rule 30 holds at every site at every integer time of the limiting world. -/
theorem dynamics {N P : Nat} (pos : 0<P) {u : World} (h : Sampled N P u) (s x : Int) :
    u (s+1,x)=rule (u (s,x-1)) (u (s,x)) (u (s,x+1)) := by
  obtain ⟨n,late,at_⟩ := patches h {(s+1,x),(s,x-1),(s,x),(s,x+1)} ((-s).toNat+1)
  have bound := Nat.le_mul_of_pos_right n pos
  rw [←at_ (s+1,x) (by simp),←at_ (s,x-1) (by simp),←at_ (s,x) (by simp),
    ←at_ (s,x+1) (by simp)]
  simp only [sample]
  rw [show (((N+n*P:Nat):Int)+(s+1)).toNat = (((N+n*P:Nat):Int)+s).toNat+1 by omega]
  rfl

/-- The entire periodic center extends across negative times. Its positive
part retains the exact prescribed phase rather than an arbitrary rotation. -/
theorem center {N P : Nat} (pos : 0<P) (period : ∀ t≥N,cell (t+P) 0=cell t 0)
    {u : World} (h : Sampled N P u) :
    (∀ s : Int,u (s+P,0)=u (s,0)) ∧ (∀ s : Nat,u ((s:Int),0)=cell (N+s) 0) := by
  constructor
  · intro s
    obtain ⟨n,late,at_⟩ := patches h {(s+(P:Int),0),(s,0)} ((-s).toNat+1)
    have bound := Nat.le_mul_of_pos_right n pos
    rw [←at_ (s+P,0) (by simp),←at_ (s,0) (by simp)]
    simp only [sample]
    rw [show (((N+n*P:Nat):Int)+(s+P)).toNat=(((N+n*P:Nat):Int)+s).toNat+P by omega,
      period _ (by omega)]
  · intro s
    obtain ⟨n,_,at_⟩ := patches h {((s:Int),0)} 0
    rw [←at_ ((s:Int),0) (by simp)]
    simp only [sample]
    rw [show (((N+n*P:Nat):Int)+(s:Int)).toNat=N+s+n*P by omega]
    exact periodic_mul (f:=fun t=>cell t 0) period n (N+s) (by omega)

/-- Every cofinally recurring actual eastern word extends to a single
two-sided spacetime limit. The entire ray and both time directions are
taken along the same strictly increasing subsequence. -/
theorem lift {N P k : Nat} (w : Word k)
    (often : ∀ A, ∃ n ≥ A, RichReturn.word N P k n=w) :
    ∃ u : World, Sampled N P u ∧ ∀ j : Fin k, u (0,(j.val+1:Nat))=w j := by
  obtain ⟨u,f,grows,seen,lim⟩ := compact (sample N P)
    (fun n=>RichReturn.word N P k n=w) often
  refine ⟨u,⟨f,grows,lim⟩,?_⟩
  intro j
  obtain ⟨a,exact_⟩ := (lim (0,((j.val+1:Nat):Int))).exists
  rw [←exact_]
  simpa only [sample,Int.add_zero,Int.toNat_natCast,RichReturn.word,ReservoirBranch.prefix] using congrFun (seen a) j

/-- The two colliding recurrent words give distinct eastern rays of two
genuine spacetime limits on the same singleton phase. -/
theorem collision (N P K H k : Nat) (pos : 0<P) (hk : 0<k) (cap : K≤k)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) (mark : Word K → Prop)
    (visits : ∀ a, ∃ m, a≤m ∧ m≤a+H ∧ mark (RichReturn.word N P K m)) :
    ∃ u v : World, Sampled N P u ∧ Sampled N P v ∧
      (∀ j : Fin k, u (0,(j.val+1:Nat))=v (0,(j.val+1:Nat))) ∧
      ∃ j : Fin (k+(H+1)*P), k≤j.val ∧ u (0,(j.val+1:Nat))≠v (0,(j.val+1:Nat)) := by
  obtain ⟨a,b,ne,agree,ha,hb⟩ := RichReturn.recurrent_split N P K H k pos hk cap period mark visits
  obtain ⟨u,hu,ua⟩ := lift a (fun A => by
    obtain ⟨n,hn,_,e⟩ := ha A; exact ⟨n,hn,e⟩)
  obtain ⟨v,hv,vb⟩ := lift b (fun A => by
    obtain ⟨n,hn,_,e⟩ := hb A; exact ⟨n,hn,e⟩)
  refine ⟨u,v,hu,hv,?_,?_⟩
  · intro j
    let z : Fin (k+(H+1)*P) := ⟨j.val,by omega⟩
    exact (ua z).trans ((congrFun agree j).trans (vb z).symm)
  · obtain ⟨j,off⟩ : ∃ j, a j ≠ b j := by by_contra! no; exact ne (funext no)
    refine ⟨j,?_,by rwa [ua j,vb j]⟩
    by_contra! small
    exact off (congrFun agree ⟨j.val,small⟩)

end Rule30Submission.LimitPair
