import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace Rule30Submission.ReservoirCount

abbrev Word (k : Nat) := Fin k → Bool

def «prefix» (rows : Nat → Nat → Bool) (k t : Nat) : Word k := fun i => rows t i.val

def recurs (rows : Nat → Nat → Bool) (k : Nat) (w : Word k) :=
  ∀ N, ∃ t≥N, «prefix» rows k t=w

noncomputable def reservoir (rows : Nat → Nat → Bool) (k : Nat) : Finset (Word k) := by
  classical exact Finset.univ.filter (recurs rows k)

private theorem member (rows : Nat → Nat → Bool) (k : Nat) (w : Word k) :
    w∈reservoir rows k ↔ recurs rows k w := by classical simp [reservoir]

/-- After a common cutoff every word observed at a fixed width recurs
    unboundedly often; there are only finitely many words to discard. -/
private theorem stable (rows : Nat → Nat → Bool) (k : Nat) :
    ∃ N,∀ t≥N, recurs rows k («prefix» rows k t) := by
  classical
  let dead (w : Word k) := ∃ a,∀ u≥a,«prefix» rows k u≠w
  let stop (w : Word k) := if h : dead w then h.choose else 0
  refine ⟨∑ w,stop w,?_⟩
  intro t late m
  by_contra! never
  let w := «prefix» rows k t
  have h : dead w := ⟨m,never⟩
  have lt : stop w ≤ ∑ i,stop i :=
    Finset.single_le_sum (f:=stop) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  have wait : h.choose≤t := by simpa [stop,h] using lt.trans late
  exact h.choose_spec t wait rfl

def shorten {k l : Nat} (h : k≤l) (w : Word l) : Word k :=
  fun i => w ⟨i.val,i.isLt.trans_le h⟩

abbrev Branched (rows : Nat → Nat → Bool) (k P : Nat) :=
  ∀ N, ∃ t≥N,∃ s≥N, «prefix» rows k t=«prefix» rows k s ∧
    «prefix» rows (k+P) t≠«prefix» rows (k+P) s

/-- A split arbitrarily far out at a fixed width yields one fixed pair
    of extensions, each of which occurs arbitrarily far out. -/
theorem cofinal_branch (rows : Nat → Nat → Bool) (k P : Nat) (grow : Branched rows k P) :
    ∃ w z : Word (k+P), w≠z ∧
      (∀ i : Fin k,w ⟨i.val,by omega⟩ = z ⟨i.val,by omega⟩) ∧
      recurs rows (k+P) w ∧ recurs rows (k+P) z := by
  obtain ⟨N,late⟩ := stable rows (k+P)
  obtain ⟨t,ht,s,hs,eqv,ne⟩ := grow N
  exact ⟨_,_,ne,fun i => congrFun eqv i,late t ht,late s hs⟩

private theorem increases (rows : Nat → Nat → Bool) (k P : Nat) (grow : Branched rows k P) :
    (reservoir rows k).card < (reservoir rows (k+P)).card := by
  classical
  let drop (w : ↥(reservoir rows (k+P))) : ↥(reservoir rows k) :=
    ⟨shorten (by omega) w.val,(member rows k _).mpr (by
      intro N
      obtain ⟨t,late,hit⟩:=(member _ _ _).mp w.property N
      exact ⟨t,late,congrArg (shorten (show k≤k+P by omega)) hit⟩)⟩
  have onto : Function.Surjective drop := by
    intro w
    obtain ⟨N,safe⟩ := stable rows (k+P)
    obtain ⟨t,late,hit⟩ := (member _ _ _).mp w.property N
    exact ⟨⟨_,(member _ _ _).mpr (safe t late)⟩,Subtype.ext hit⟩
  have coll : ¬Function.Injective drop := by
    intro inj
    obtain ⟨w,z,ne,same,hw,hz⟩:=cofinal_branch _ _ _ grow
    let a : ↥(reservoir rows (k+P)) := ⟨w,(member _ _ _).mpr hw⟩
    let b : ↥(reservoir rows (k+P)) := ⟨z,(member _ _ _).mpr hz⟩
    have eqv : drop a=drop b := Subtype.ext (funext same)
    exact ne (congrArg Subtype.val (inj eqv))
  simpa only [Fintype.card_coe] using Fintype.card_lt_of_surjective_not_injective drop onto coll

/-- Each valid branching step adds at least one *cofinally recurrent*
    word to the initial one-bit reservoir. -/
theorem additive (rows : Nat → Nat → Bool) (P n : Nat)
    (grow : ∀ k,0<k → Branched rows k P) :
    (reservoir rows 1).card+n≤(reservoir rows (1+n*P)).card := by
  induction n with
  | zero =>
    have h : (1:Nat)=1+0*P := by omega
    exact le_of_eq (congrArg (fun k => (reservoir rows k).card) h)
  | succ n ih =>
    have lt := increases rows (1+n*P) P (grow _ (by omega))
    rw [Nat.succ_mul,show 1+(n*P+P)=(1+n*P)+P by omega]
    omega

theorem growth (rows : Nat → Nat → Bool) (P n : Nat) (grow : ∀ k,0<k → Branched rows k P) :
    n+1≤(reservoir rows (1+n*P)).card := by
  obtain ⟨N,safe⟩ := stable rows 1
  have pos := Finset.card_pos.mpr (show (reservoir rows 1).Nonempty from
    ⟨_,(member _ _ _).mpr (safe N (le_refl _))⟩)
  have h := additive rows P n grow
  omega

end Rule30Submission.ReservoirCount
