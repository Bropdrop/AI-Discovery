import RichReturn
import RecurrentComponent

namespace Rule30Submission.LiftedFork
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission ReservoirCount RichReturn RecurrentComponent

private theorem lift_word (N P K W L : Nat) (le : W≤L) (mark : Word K → Prop)
    {u : Word W} (seen : Repeats N P K mark W u) :
    ∃ x, Cofinal (word N P L) x ∧ shorten le x = u := by
  apply (cofinal_image (shorten le) (word N P L) u).mp
  intro B
  obtain ⟨t,ht,_,eq⟩ := seen B
  exact ⟨t,ht,eq⟩

/-- Projection from every wider sound phase graph keeps both words in one
component. The two recurrent representatives may depend on the width. -/
def Together (N P W : Nat) (u v : Word W) : Prop :=
  ∀ L (le : W≤L) (E : Word L → Word L → Prop),
    (∀ t,E (word N P L t) (word N P L (t+1))) →
    ∃ x y, Cofinal (word N P L) x ∧ Cofinal (word N P L) y ∧
      shorten le x=u ∧ shorten le y=v ∧ Mutual E x y

/-- One fixed pair of distinct marked extensions must lift together at every
greater width in any sound finite phase graph. The lifts are actual recurrent
words. The depth and the graph may be chosen after seeing the pair. -/
theorem persistent (N P K H k : Nat) (pos : 0<P) (hk : 0<k) (cap : K≤k)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) (mark : Word K → Prop)
    (visits : ∀ a, ∃ m, a≤m ∧ m≤a+H ∧ mark (word N P K m)) :
    let W := k+(H+1)*P
    ∃ u v : Word W, u≠v ∧ shorten (by omega : k≤W) u=shorten (by omega : k≤W) v ∧
      mark (shorten (by omega : K≤W) u) ∧ mark (shorten (by omega : K≤W) v) ∧
      Together N P W u v := by
  let W := k+(H+1)*P
  obtain ⟨u,v,diff,common,hu,hv⟩ := recurrent_split N P K H k pos hk cap period mark visits
  obtain ⟨i,_,markedU,eu⟩ := hu 0
  obtain ⟨j,_,markedV,ev⟩ := hv 0
  refine ⟨u,v,diff,common,?_,?_,?_⟩
  · rw [←eu]
    exact markedU
  · rw [←ev]
    exact markedV
  · intro L le E path
    obtain ⟨x,rx,px⟩ := lift_word N P K W L le mark hu
    obtain ⟨y,ry,py⟩ := lift_word N P K W L le mark hv
    obtain ⟨_,_,inside,_⟩ := component (word N P L) E path
    have a := inside x rx
    have b := inside y ry
    exact ⟨x,y,rx,ry,px,py,a.2.trans b.1,b.2.trans a.1⟩

/-- Positive eastern population is marked on a fixed initial K sites. -/
theorem rich_pair (N P b : Nat) (pos : 0<P)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ K H : Nat, ∀ k, 0<k → K≤k →
      let W := k+(H+1)*P
      ∃ u v : Word W, u≠v ∧ shorten (by omega : k≤W) u=shorten (by omega : k≤W) v ∧
        RichImage.popMark W K b u ∧ RichImage.popMark W K b v ∧ Together N P W u v := by
  obtain ⟨K,H,good⟩ := RichImage.marked_often N P b pos period
  refine ⟨K,H,?_⟩
  intro k hk cap
  obtain ⟨u,v,ne,same,mu,mv,all⟩ := persistent N P K H k pos hk cap period
    (RichImage.popMark K K b) (good K le_rfl)
  exact ⟨u,v,ne,same,(RichImage.popMark_truncate (by omega) u).2 mu,
    (RichImage.popMark_truncate (by omega) v).2 mv,all⟩

/-- A concrete separation target with no unspecified window or waiting time.
Each word has length 4P and the common first 2P sites contain a black cell. -/
theorem four_periods (N P : Nat) (pos : 0<P)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ u v : Word (4*P), u≠v ∧
      shorten (by omega : 2*P≤4*P) u=shorten (by omega : 2*P≤4*P) v ∧
      RichImage.popMark (4*P) (2*P) 0 u ∧ RichImage.popMark (4*P) (2*P) 0 v ∧
      Together N P (4*P) u v := by
  have pair := persistent N P (2*P) 1 (2*P) pos (by omega) le_rfl period
    (RichImage.popMark (2*P) (2*P) 0) (RichImage.one_often N P pos period (2*P) le_rfl)
  let claim (W : Nat) := ∃ le : 2*P≤W, ∃ u v : Word W, u≠v ∧ shorten le u=shorten le v ∧
    RichImage.popMark W (2*P) 0 u ∧ RichImage.popMark W (2*P) 0 v ∧ Together N P W u v
  have found : claim (2*P+(1+1)*P) := by
    obtain ⟨u,v,ne,same,mu,mv,all⟩ := pair
    exact ⟨by omega,u,v,ne,same,(RichImage.popMark_truncate (by omega) u).2 mu,
      (RichImage.popMark_truncate (by omega) v).2 mv,all⟩
  have size : 2*P+(1+1)*P=4*P := by omega
  have atFour : claim (4*P) := size ▸ found
  obtain ⟨_,u,v,result⟩ := atFour
  exact ⟨u,v,result⟩

end Rule30Submission.LiftedFork
