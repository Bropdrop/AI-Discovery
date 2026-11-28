import Rule30Submission
import Ruliology.CellularAutomata.Rule30ControlledResponse

namespace Rule30Submission.Ancestors

open Ruliology.CellularAutomata Rule30Realization Rule30Jen Rule30Prize

abbrev Config := Int → Bool
abbrev Trace := Nat → Bool
def edited (x : Config) (s : Finset Int) (i : Int) :=
  if i ∈ s then !(x i) else x i
def Observes (x : Config) (b : Trace) (N : Nat) :=
  ∀ t ≤ N, evol x t 0 = b t
def Realizes (x : Config) (b : Trace) := ∀ t, evol x t 0 = b t
def box (N : Nat) := Finset.Icc (-(N : Int)) (N : Int)

private theorem cone {x y : Config} (t : Nat) (i : Int)
    (h : ∀ j, i-t ≤ j → j ≤ i+t → x j=y j) : evol x t i=evol y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    unfold evol
    rw [ih (i-1) (fun j a b => h _ (by omega) (by omega)),
      ih i (fun j a b => h _ (by omega) (by omega)),
      ih (i+1) (fun j a b => h _ (by omega) (by omega))]

private theorem in_box {i : Int} {m n : Nat} (h : i ∈ box m) (le : m ≤ n) : i ∈ box n := by
  simp only [box, Finset.mem_Icc] at *
  omega

/-- Branch only at sites inside the cone of an observed wrong bit. At the
minimum edit budget, a single horizon isolates every successful completion. -/
private theorem isolate_from (x : Config) (b : Trace) (k : Nat) (f : Finset Int)
    (minimal : ∀ s : Finset Int, f ⊆ s → s.card < f.card+k → ¬Realizes (edited x s) b) :
    ∃ N, ∀ s : Finset Int, f ⊆ s → s.card ≤ f.card+k → Observes (edited x s) b N →
      Realizes (edited x s) b ∧ s ⊆ f ∪ box N := by
  classical
  induction k generalizing f with
  | zero =>
    by_cases ok : Realizes (edited x f) b
    · refine ⟨0,fun s sub size _ => ?_⟩
      have h := Finset.eq_of_subset_of_card_le sub (by omega)
      subst s
      exact ⟨ok, Finset.subset_union_left⟩
    · obtain ⟨t,wrong⟩ : ∃ t, evol (edited x f) t 0 ≠ b t := by
        simpa [Realizes] using ok
      refine ⟨t,fun s sub size seen => ?_⟩
      have h := Finset.eq_of_subset_of_card_le sub (by omega)
      subst s
      exact (wrong (seen _ le_rfl)).elim
  | succ k ih =>
    have bad := minimal f (by rfl) (by omega)
    obtain ⟨t,wrong⟩ : ∃ t, evol (edited x f) t 0 ≠ b t := by simpa [Realizes] using bad
    let sites := box t \ f
    have branches (i : Int) : ∃ N, ∀ s : Finset Int, insert i f ⊆ s →
        s.card ≤ (insert i f).card+k → Observes (edited x s) b N →
        Realizes (edited x s) b ∧ s ⊆ insert i f ∪ box N := by
      apply ih
      intro s sub size
      exact minimal s (Finset.Subset.trans (Finset.subset_insert _ _) sub)
        (by have := Finset.card_insert_le i f; omega)
    choose horizon hh using branches
    let N := max t (sites.sup horizon)
    have ht : t≤N := Nat.le_max_left _ _
    refine ⟨N,fun s sub size seen => ?_⟩
    have hit : ∃ i ∈ sites, i ∈ s := by
      by_contra! none
      apply wrong
      refine (cone t 0 ?_).trans (seen t ht)
      intro i lo hi
      have inbox : i ∈ box t := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      by_cases mem : i ∈ f
      · simp [edited,mem,sub mem]
      · have free := none i (Finset.mem_sdiff.mpr ⟨inbox,mem⟩)
        simp [edited,mem,free]
    obtain ⟨i,hi,his⟩ := hit
    have hm := Finset.mem_sdiff.mp hi
    have bound : horizon i ≤ N := (Finset.le_sup hi).trans (Nat.le_max_right _ _)
    obtain ⟨yes,loc⟩ := hh i s (Finset.insert_subset his sub)
      (by rw [Finset.card_insert_of_notMem hm.2]; omega)
      (fun j hj => seen j (hj.trans bound))
    refine ⟨yes,fun j hj => ?_⟩
    rcases Finset.mem_union.mp (loc hj) with old|win
    · rcases Finset.mem_insert.mp old with rfl|old
      · exact Finset.mem_union_right _ (in_box hm.1 ht)
      · exact Finset.mem_union_left _ old
    · exact Finset.mem_union_right _ (in_box win bound)

/-- The finite list is all subsets of the indicated light cone within budget
that pass the finite trace test. It includes all two-sided minimizers. -/
theorem optimal_ancestor_isolation (x : Config) (b : Trace) (K : Nat)
    (lower : ∀ s : Finset Int, s.card<K → ¬Realizes (edited x s) b) :
    ∃ N, ∀ s : Finset Int, s.card≤K → Observes (edited x s) b N →
      Realizes (edited x s) b ∧ s ⊆ box N := by
  simpa using isolate_from x b K ∅ (by simpa using lower)

/-- The radius can vary with the horizon. The budget may not. -/
theorem bounded_edits_iff (x : Config) (b : Trace) (K : Nat) :
    (∃ s : Finset Int, s.card≤K ∧ Realizes (edited x s) b) ↔
    ∀ n, ∃ s : Finset Int, s.card≤K ∧ s ⊆ box n ∧ Observes (edited x s) b n := by
  classical
  constructor
  · rintro ⟨s,size,ok⟩ n
    refine ⟨s ∩ box n, (Finset.card_le_card Finset.inter_subset_left).trans size,
      Finset.inter_subset_right,fun t ht => ?_⟩
    refine (cone t 0 ?_).trans (ok t)
    intro i lo hi
    have hb : i ∈ box n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    simp [edited,hb]
  · intro every
    by_contra! none
    obtain ⟨N,h⟩ := optimal_ancestor_isolation x b K (fun s hs => none s hs.le)
    obtain ⟨s,hs,_,seen⟩ := every N
    exact none s hs (h s hs seen).1

/-- One spare edit suffices for an arbitrarily delayed error. -/
theorem spare_edit_delays_error {x : Config} {b : Trace} (s : Finset Int)
    (ok : Realizes (edited x s) b) (k : Nat) :
    ∃ v : Finset Int, v.card ≤ s.card+1 ∧
      (∀ t < k, evol (edited x v) t 0=b t) ∧ evol (edited x v) k 0 ≠ b k := by
  classical
  let p : Int := -(k : Int)
  let v := if p∈s then s.erase p else insert p s
  have eq (i : Int) (h : p < i) : edited x v i=edited x s i := by
    have ne : i≠p := by omega
    by_cases mem : p∈s <;> simp [v,mem,edited,ne]
  have ne : edited x v p ≠ edited x s p := by
    by_cases mem : p∈s <;> cases hx : x p <;> simp [v,mem,edited,hx]
  refine ⟨v,?_,fun t ht => (cone t 0 (fun j lo _ => eq j (by dsimp [p]; omega))).trans (ok t),?_⟩
  · by_cases mem : p∈s
    · exact (show v.card≤s.card by simp [v,mem]).trans (by omega)
    · simp [v,mem]
  · have wave := (Sync.ballistic_difference ne eq k).1
    simpa [p,ok k] using wave

def row (s : Finset Int) : Config := edited (fun _ => false) s
def history (s : Finset Int) : Trace := fun t => evol (row s) t 0

@[simp] private theorem row_black {s : Finset Int} {i : Int} : row s i=true ↔ i∈s := by
  by_cases h : i∈s <;> simp [row,edited,h]

/-- Finite support has a uniformly bounded population across all prefix
witnesses. Each finite test uses only a computable finite search space. -/
theorem finite_ancestry_iff (b : Trace) :
    (∃ s : Finset Int, Realizes (row s) b) ↔
    ∃ K, ∀ n, ∃ s : Finset Int, s.card≤K ∧ s ⊆ box n ∧ Observes (row s) b n := by
  constructor
  · rintro ⟨s,ok⟩
    exact ⟨s.card,(bounded_edits_iff (fun _ => false) b s.card).mp ⟨s,le_rfl,ok⟩⟩
  · rintro ⟨K,h⟩
    obtain ⟨s,_,ok⟩ := (bounded_edits_iff (fun _ => false) b K).mpr h
    exact ⟨s,ok⟩

private theorem later_insert (s : Finset Int) (k : Nat) (free : -(k : Int) ∉ s) :
    (∀ j < k, history (insert (-(k : Int)) s) j=history s j) ∧
      history (insert (-(k : Int)) s) k ≠ history s k := by
  have eq (i : Int) (hi : -(k : Int) < i) : row (insert (-(k : Int)) s) i=row s i := by
    simp [row,edited,show i ≠ -(k : Int) by omega]
  have ne : row (insert (-(k : Int)) s) (-(k : Int)) ≠ row s (-(k : Int)) := by
    simp [row,edited,free]
  refine ⟨fun j hj => cone j 0 (fun i lo _ => eq i (by omega)),?_⟩
  simpa [history] using (Sync.ballistic_difference ne eq k).1

/-- Starting from any physical seed and any observed prefix, add K distant
left black cells. A finite output word now forces at least K black cells in
EVERY two-sided initial configuration that is finite and matches it. -/
theorem force_ancestral_budget (s : Finset Int) (H D K : Nat) :
    ∃ (v : Finset Int) (N : Nat), H≤N ∧ s⊆v ∧ v.card=s.card+K ∧
      (∀ i ∈ v, i ∉ s → i < -(D : Int)) ∧ Observes (row v) (history s) H ∧
      ∀ w : Finset Int, w.card<K → ¬Observes (row w) (history v) N := by
  classical
  induction K with
  | zero =>
    exact ⟨s,H,le_rfl,by rfl,by simp,fun _ hi hn => (hn hi).elim,fun _ _ => rfl,
      fun _ hk => by omega⟩
  | succ K ih =>
    obtain ⟨v,L,hL,sub,card,far,common,exclude⟩ := ih
    obtain ⟨A,stop⟩ := optimal_ancestor_isolation (fun _ => false) (history v) K
      (fun w hw h => exclude w hw (fun j _ => h j))
    let k := max (max L A) (max D (v.sup Int.natAbs))+1
    have bounds : L<k ∧ A<k ∧ D<k ∧ v.sup Int.natAbs<k := by dsimp [k]; omega
    have fresh : -(k : Int) ∉ v := by
      intro h
      have le := Finset.le_sup (f:=Int.natAbs) h
      simp at le
      omega
    let p : Int := -(k : Int)
    obtain ⟨same,diff⟩ := later_insert v k fresh
    refine ⟨insert p v,k,by omega, sub.trans (Finset.subset_insert _ _),?_,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,card]; omega
    · intro i hi hn
      rcases Finset.mem_insert.mp hi with rfl|old
      · dsimp [p]; omega
      · exact far i old hn
    · intro j hj
      exact (same j (by omega)).trans (common j hj)
    · intro w hw obs
      have earlier : Observes (row w) (history v) A :=
        fun j hj => (obs j (by omega)).trans (same j (by omega))
      have real := (stop w (by omega) earlier).1
      exact diff ((obs k le_rfl).symm.trans (real k))

def blackRow (T : Nat) : Finset Int := (box T).filter (fun i => cell T i = true)

private theorem row_blackRow (T : Nat) : row (blackRow T)=cell T := by
  funext i
  by_cases hb : i∈box T
  · cases h : cell T i <;> simp [blackRow,row,edited,h,hb]
  · have hz : cell T i=false := by
      simp only [box,Finset.mem_Icc] at hb
      by_cases h : i < -(T : Int)
      · exact cell_eq_false_of_lt _ _ h
      · exact Rule30Diagonals.cell_eq_false_of_gt _ _ (by omega)
    simp [blackRow,row,edited,hz,hb]

private theorem restart (T j : Nat) (i : Int) : evol (cell T) j i=cell (T+j) i := by
  induction j generalizing i with
  | zero => simp [evol]
  | succ j ih => simp [evol,cell,ih]

private theorem prefix_left {R y : Config} {b : Trace}
    (right : ∀ i : Int, 1 ≤ i → y i=R i) (N : Nat) (obs : Observes y b N)
    (j : Nat) (hj : j≤N) : conf R b (-(j : Int))=y (-(j : Int)) := by
  let c := fun t => evol y t 0
  have eq : conf R c=y := unique
    (fun i hi => ((realize R c).1 i hi).trans (right i hi).symm)
    (fun t => (realize R c).2 t)
  rw [← congrFun eq (-(j : Int))]
  simp only [conf,show ¬ 1 ≤ -(j : Int) by omega,ite_false,neg_neg,Int.toNat_natCast]
  exact lc_congr R j 0 (fun z hz => (obs z (by omega)).symm)

/-- A finite forbidden word at any real singleton age. Its periodically
repeated completions exclude all row budgets below the stated threshold even
with both halves free. With the actual right half they force all marked
exterior black ancestors simultaneously. -/
theorem singleton_forbidden_word (T H m : Nat) :
    ∃ (v f : Finset Int) (N : Nat), H≤N ∧ m≤f.card ∧
      (∀ i∈f, i < -(T : Int)) ∧
      (∀ j ≤ H, history v j=center (T+j)) ∧
      ∀ b : Trace, (∀ j ≤ N, b j=history v j) →
        (∀ w : Finset Int, w.card < (blackRow T).card+m → ¬Realizes (row w) b) ∧
        (∀ i∈f, Sync.rebuilt T b i=true) := by
  classical
  let s := blackRow T
  obtain ⟨v,L,hL,sub,sz,far,obs,exc⟩ := force_ancestral_budget s H T (s.card+m)
  let f := v \ s
  let N := max L (v.sup Int.natAbs)
  have big : L≤N := Nat.le_max_left _ _
  have ext (i : Int) (hi : i∈f) := far i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  refine ⟨v,f,N,by omega,?_,ext,?_,?_⟩
  · dsimp [f]; rw [Finset.card_sdiff_of_subset sub]; omega
  · intro j hj
    have e := obs j hj
    simpa [history,s,row_blackRow,restart,center] using e
  · intro b agree
    constructor
    · intro w hw h
      exact exc w hw (fun j hj => (h j).trans (agree j (hj.trans big)))
    · intro i hi
      have hv := (Finset.mem_sdiff.mp hi).1
      have hx := ext i hi
      have right (a : Int) (ha : 1≤a) : row v a=cell T a := by
        rw [← row_blackRow T]
        change row v a=row s a
        by_cases has : a∈s
        · exact (row_black.mpr (sub has)).trans (row_black.mpr has).symm
        · have abs : a∉v := fun e => (by have := far a e has; omega)
          simp [row,edited,abs,has]
      have hj : i.natAbs ≤ N := (Finset.le_sup (f:=Int.natAbs) hv).trans (Nat.le_max_right _ _)
      have z := prefix_left right N (fun j h => (agree j h).symm) i.natAbs hj
      rw [show -(i.natAbs : Int)=i by omega] at z
      exact z.trans (row_black.mpr hv)

theorem periodic_completions (b : Trace) {N P : Nat} (hp : N<P) :
    ∃ d : Trace, (∀ t, d (t+P)=d t) ∧ ∀ j ≤ N, d j=b j := by
  refine ⟨fun t => b (t%P),fun t => ?_,fun j hj => ?_⟩
  · simp
  · exact congrArg b (Nat.mod_eq_of_lt (by omega))

def Budget (x : Config) (k : Nat) (b : Trace) :=
  ∃ s : Finset Int, s.card≤k ∧ Realizes (edited x s) b

/-- Sequence-space accumulation uses genuine distinct histories agreeing on
arbitrarily long prefixes. This is the first Cantor–Bendixson derivative. -/
def Accum (family : Trace → Prop) (b : Trace) :=
  ∀ n, ∃ c, family c ∧ c≠b ∧ ∀ j ≤ n, c j=b j

theorem derivative_budget (x : Config) (k : Nat) (b : Trace) :
    Accum (Budget x (k+1)) b ↔ Budget x k b := by
  constructor
  · intro limits
    by_contra h
    have small (s : Finset Int) (hs : s.card < k+1) : ¬Realizes (edited x s) b :=
      fun yes => h ⟨s,by omega,yes⟩
    obtain ⟨N,stop⟩ := optimal_ancestor_isolation x b (k+1) small
    obtain ⟨c,⟨s,hs,real⟩,different,prefixEq⟩ := limits N
    have exactB := (stop s hs (fun j hj => (real j).trans (prefixEq j hj))).1
    exact different (funext (fun j => (real j).symm.trans (exactB j)))
  · rintro ⟨s,hs,real⟩ n
    obtain ⟨v,hv,early,late⟩ := spare_edit_delays_error s real (n+1)
    refine ⟨fun t => evol (edited x v) t 0,⟨v,by omega,fun _ => rfl⟩,
      fun eq => late (congrFun eq (n+1)),fun j hj => early _ (by omega)⟩

open Rule30ControlledResponse (splice word tail_011_center)

def ageOne : Finset Int := {-1,0,1}
def ageOneTwin : Finset Int := {-1,0,2}

private theorem age_one_step (alt : Bool) :
    evol (row (if alt then ageOneTwin else ageOne)) 1 =
      splice (row {-2,-1}) (word (if alt then [false,true,true] else [false,true])) := by
  funext p
  by_cases lo : p < -2
  · have a : p-1 < -2 := by omega
    have c : p+1 < 0 := by omega
    have d : p+1 ≠ -1 := by omega
    cases alt <;>
      simp [evol,rule,splice,ageOne,ageOneTwin,row,edited,show p ≤ 0 by omega,
        show p-1 ≠ -1 by omega,show p-1 ≠ 0 by omega,show p-1 ≠ 1 by omega,show p-1 ≠ 2 by omega,
        show p ≠ -2 by omega,show p ≠ -1 by omega,show p ≠ 0 by omega,show p ≠ 1 by omega,
        show p ≠ 2 by omega,show p+1 ≠ -1 by omega,show p+1 ≠ 0 by omega,
        show p+1 ≠ 1 by omega,show p+1 ≠ 2 by omega]
  by_cases hi : 3 < p
  · obtain ⟨k,hk⟩ : ∃ k : Nat, p.toNat-1=k+3 := ⟨p.toNat-4,by omega⟩
    cases alt <;>
      simp [evol,rule,splice,ageOne,ageOneTwin,row,edited,show ¬p ≤ 0 by omega,
        hk,word,List.getD,show p-1 ≠ -1 by omega,show p-1 ≠ 0 by omega,
        show p-1 ≠ 1 by omega,show p-1 ≠ 2 by omega,show p≠ -1 by omega,show p≠0 by omega,
        show p≠1 by omega,show p≠2 by omega,show p+1≠ -1 by omega,show p+1≠0 by omega,
        show p+1≠1 by omega,show p+1≠2 by omega]
  · interval_cases p <;> cases alt <;> decide

theorem age_one_twin_history : history ageOneTwin=history ageOne := by
  funext t
  cases t with
  | zero => decide
  | succ t =>
    change evol (row ageOneTwin) (t+1) 0 = evol (row ageOne) (t+1) 0
    rw [show t+1=1+t by omega,← Rule30ZeroBoundaryBarriers.evol_restart,
      ← Rule30ZeroBoundaryBarriers.evol_restart]
    exact (congrArg (fun x => evol x t 0) (age_one_step true)).trans
      ((tail_011_center (row {-2,-1}) [] t).trans
        (congrArg (fun x => evol x t 0) (age_one_step false)).symm)

/-- Exact two-sided classification with a 3-black budget. A fourth sample
removes the last spurious three-cell seed; two exact histories survive. -/
theorem four_samples_classify (s : Finset Int) (hs : s.card≤3) :
    Observes (row s) (history ageOne) 3 ↔ s=ageOne ∨ s=ageOneTwin := by
  classical
  constructor
  · intro obs
    have origin : (0:Int)∈s := row_black.mp ((obs 0 (by decide)).trans (by decide))
    have left : (-1:Int)∈s := by
      by_contra no
      have e := (obs 1 (by decide)).trans (show history ageOne 1=false by decide)
      change rule (row s (-1)) (row s 0) (row s 1) = false at e
      simp [rule,row,edited,origin,no] at e
    let f : Finset Int := {-1,0}
    have sub : f⊆s := by
      intro i hi
      rcases (show i = -1 ∨ i=0 by simpa [f] using hi) with rfl|rfl
      · exact left
      · exact origin
    have hit : ∃ i ∈ box 2, i∉f ∧ i∈s := by
      by_contra! none
      have eq : history f 2=evol (row s) 2 0 := by
        apply cone
        intro i lo hi
        have hm : i ∈ box 2 := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        by_cases mem : i ∈ f
        · exact (row_black.mpr mem).trans (row_black.mpr (sub mem)).symm
        · simp [row,edited,mem,none i hm mem]
      have wrong : history f 2 ≠ history ageOne 2 := by decide
      exact wrong (eq.trans (obs 2 (by decide)))
    obtain ⟨i,hm,fresh,mem⟩ := hit
    have count : f.card=2 := by decide
    have same : insert i f=s := Finset.eq_of_subset_of_card_le (Finset.insert_subset mem sub)
      (by rw [Finset.card_insert_of_notMem fresh,count]; omega)
    have loc := Finset.mem_Icc.mp hm
    have possible : i = -2 ∨ i = 1 ∨ i = 2 := by
      simp only [f,Finset.mem_insert,Finset.mem_singleton] at fresh
      change -(2:Int) ≤ i ∧ i ≤ 2 at loc
      omega
    rcases possible with rfl|rfl|rfl
    · have expected := obs 3 (by decide)
      rw [← same] at expected
      exact ((show history (insert (-2) f) 3 ≠ history ageOne 3 by decide) expected).elim
    · left; exact same.symm.trans (by decide)
    · right; exact same.symm.trans (by decide)
  · rintro (rfl|rfl)
    · exact fun _ _ => rfl
    · exact fun j _ => congrFun age_one_twin_history j

/-- A concrete sharp population obstruction with arbitrary first error k.
The periodic word agrees with the actual age-one history through k-1. Its
first k+1 observations require exactly four black cells. -/
theorem age_one_periodic_cost (k : Nat) (hk : 4≤k) :
    ∃ b : Trace, (∀ t, b (t+(k+1))=b t) ∧ (∀ t < k, b t=history ageOne t) ∧
      b k≠history ageOne k ∧ (∃ v : Finset Int, v.card=4 ∧ Observes (row v) b k) ∧
      ∀ s : Finset Int, s.card≤3 → ¬Observes (row s) b k := by
  let v := insert (-(k:Int)) ageOne
  have fresh : -(k:Int)∉ageOne := by
    simp only [ageOne,Finset.mem_insert,Finset.mem_singleton]; omega
  obtain ⟨same,ne⟩ := later_insert ageOne k fresh
  obtain ⟨b,per,agree⟩ := periodic_completions (history v) (N:=k) (P:=k+1) (by omega)
  refine ⟨b,per,fun j hj => (agree j hj.le).trans (same j hj),?_,⟨v,?_,fun j hj => (agree j hj).symm⟩,?_⟩
  · exact fun h => ne ((agree k le_rfl).symm.trans h)
  · rw [Finset.card_insert_of_notMem fresh]; decide
  · intro s size obs
    have prefix3 : Observes (row s) (history ageOne) 3 := fun j hj =>
      (obs j (by omega)).trans ((agree j (by omega)).trans (same j (by omega)))
    have eq : history s=history ageOne :=
      ((four_samples_classify s size).mp prefix3).elim (fun e => congrArg history e)
        (fun e => (congrArg history e).trans age_one_twin_history)
    exact ne ((agree k le_rfl).symm.trans ((obs k le_rfl).symm.trans (congrFun eq k)))

theorem age_one_is_singleton_history (t : Nat) : history ageOne t=center (1+t) := by
  have cert : blackRow 1=ageOne := by decide
  change evol (row ageOne) t 0=center (1+t)
  rw [← cert,row_blackRow,restart]; rfl

/-- A center prefix of duration n+1 has at most this many possible values
under a K-black budget, including both halves and unrestricted site choices. -/
def smallWords (n K : Nat) : Finset (Fin (n+1) → Bool) :=
  (Finset.range (K+1)).biUnion fun j => ((box n).powersetCard j).image
    (fun s => fun t : Fin (n+1) => history s t)

theorem smallWords_spec (b : Trace) (n K : Nat) :
    (fun j : Fin (n+1) => b j) ∈ smallWords n K ↔
    ∃ s : Finset Int, s.card≤K ∧ Observes (row s) b n := by
  classical
  constructor
  · intro h
    obtain ⟨j,hj,inImage⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s,hs,eq⟩ := Finset.mem_image.mp inImage
    have hcard := (Finset.mem_powersetCard.mp hs).2
    exact ⟨s,by have := Finset.mem_range.mp hj; omega,
      fun t ht => congrFun eq (⟨t,by omega⟩ : Fin (n+1))⟩
  · rintro ⟨s,size,obs⟩
    obtain ⟨v,hv,sub,eq⟩ := (bounded_edits_iff (fun _ => false) (history s) K).mp
      ⟨s,size,fun _ => rfl⟩ n
    apply Finset.mem_biUnion.mpr
    refine ⟨v.card,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr
      ⟨v,Finset.mem_powersetCard.mpr ⟨sub,rfl⟩,?_⟩⟩
    funext t
    exact (eq t (by omega)).trans (obs t (by omega))

theorem periodic_word_count_bound (n K : Nat) :
    (smallWords n K).card ≤ ∑ j ∈ Finset.range (K+1), (2*n+1).choose j := by
  classical
  have size : (box n).card=2*n+1 := by simp [box,Int.card_Icc]; omega
  refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun j _ => ?_))
  exact (Finset.card_image_le).trans (le_of_eq (by rw [Finset.card_powersetCard,size]))

private theorem right_copy {s d : Nat} (ret : 2^(2*s) ∣ d) {i : Int} (hi : i∈box s) :
    cell (s+d) ((d:Int)+i)=cell s i := by
  let j := ((s:Int)-i).toNat
  have bounds := Finset.mem_Icc.mp hi
  have hj : j≤2*s := by dsimp [j]; omega
  obtain ⟨q,hq⟩ := dvd_trans (pow_dvd_pow (a:=2) hj) ret
  have e := periodic_mul (T:=0) (f:=Rule30Diagonals.R j)
    (fun t _ => Rule30Diagonals.R_periodic j t) q s (by omega)
  rw [show s+q*2^j=s+d by rw [hq,Nat.mul_comm]] at e
  simpa only [Rule30Diagonals.R,show ((s+d:Nat):Int)-j=(d:Int)+i by dsimp [j]; omega,
    show (s:Int)-j=i by dsimp [j]; omega] using e

/-- At phase-aligned dyadic returns the old row reappears on the right, a
separate central window has to pay the ancestral lower bound, and the
expanding left edge supplies one more black cell. -/
theorem phase_return_population (s P m : Nat) (per : ∀ t ≥ s, center (t+P)=center t)
    (lower : ∀ w : Finset Int, w.card<m → ¬Realizes (row w) (fun j => center (s+j))) :
    ∃ N, ∀ d, N+s<d → P ∣ d → 2^(2*s) ∣ d →
      (blackRow s).card+m+1 ≤ (blackRow (s+d)).card := by
  classical
  obtain ⟨N,stop⟩ := optimal_ancestor_isolation (fun _ => false) _ m lower
  refine ⟨N,fun d late phase ret => ?_⟩
  let all := blackRow (s+d)
  let core := all ∩ box N
  have central : m≤core.card := by
    by_contra! small
    have obs : Observes (row core) (fun j => center (s+j)) N := by
      intro j hj
      have localEq : evol (row core) j 0=evol (cell (s+d)) j 0 := by
        apply cone
        intro i lo hi
        have hin : i∈box N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        rw [← row_blackRow (s+d)]
        simp [row,edited,core,all,hin]
      obtain ⟨q,hq⟩ := phase
      have e := periodic_mul per q (s+j) (by omega)
      rw [show s+j+q*P=s+d+j by rw [hq,Nat.mul_comm q]; omega] at e
      exact localEq.trans ((restart _ _ _).trans e)
    exact lower core small (stop core small.le obs).1
  let copied := (blackRow s).image (fun i : Int => (d:Int)+i)
  have copySize : copied.card=(blackRow s).card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
  have csub : copied ⊆ all := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hb,black⟩ := Finset.mem_filter.mp ha
    have ha' := Finset.mem_Icc.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,(right_copy ret hb).trans black⟩
  have far (i : Int) (hi : i∈copied) : (N:Int) < i := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    have e := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    omega
  have dis : Disjoint copied core := Finset.disjoint_left.mpr (fun {i} hi hc => by
    have := far i hi
    have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hc).2).2
    omega)
  let edge : Int := -((s+d:Nat):Int)
  have outside : edge ∉ copied ∪ core := by
    intro h
    rcases Finset.mem_union.mp h with a|a
    · have := far edge a; dsimp [edge] at this; omega
    · have := (Finset.mem_Icc.mp (Finset.mem_inter.mp a).2).1; dsimp [edge] at this; omega
  have ed : edge∈all := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by dsimp [edge]; omega⟩,cell_left_edge _⟩
  have incl : insert edge (copied ∪ core) ⊆ all :=
    Finset.insert_subset ed (Finset.union_subset csub Finset.inter_subset_left)
  have le := Finset.card_le_card incl
  rw [Finset.card_insert_of_notMem outside,Finset.card_union_of_disjoint dis,copySize] at le
  change (blackRow s).card+m+1 ≤ all.card
  omega


private theorem row_is_finite (s : Finset Int) : Rule30PeriodTwoSideways.FinConfig (row s) := by
  refine ⟨s.sup Int.natAbs,fun i far => ?_⟩
  have no : i∉s := fun hi => (not_le_of_gt far) (Finset.le_sup (f:=Int.natAbs) hi)
  simp [row,edited,no]

theorem physical_finite_ancestry (b : Trace) :
    (∃ x : Config, Rule30PeriodTwoSideways.FinConfig x ∧ Realizes x b) ↔
    ∃ K, ∀ n, ∃ s : Finset Int, s.card≤K ∧ s ⊆ box n ∧ Observes (row s) b n := by
  rw [← finite_ancestry_iff]
  constructor
  · rintro ⟨x,⟨W,zero⟩,ok⟩
    let s := (box W).filter (fun i => x i=true)
    have eq : row s=x := by
      funext i
      by_cases hi : i∈box W
      · cases he : x i <;> simp [row,edited,s,hi,he]
      · have far : W < i.natAbs := by simp only [box,Finset.mem_Icc] at hi; omega
        simp [row,edited,s,hi,zero i far]
    exact ⟨s,eq.symm ▸ ok⟩
  · rintro ⟨s,ok⟩
    exact ⟨row s,row_is_finite s,ok⟩

/-- Forgetting the uniform population bound makes the prefix condition
vacuous: every history passes. Even the constant black trace passes. -/
theorem free_prefix (b : Trace) (n : Nat) :
    ∃ s : Finset Int, s ⊆ box n ∧ Observes (row s) b n := by
  let x := conf (fun _ => false) b
  let s := (box n).filter (fun i => x i=true)
  refine ⟨s,Finset.filter_subset _ _,fun t ht => ?_⟩
  refine (cone t 0 (y:=x) ?_).trans ((realize (fun _ => false) b).2 t)
  intro i lo hi
  have h : i∈box n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  cases e : x i <;> simp [s,row,edited,h,e]

theorem black_trace_forces_unbounded_budget (K : Nat) :
    ∃ n, ∀ s : Finset Int, s.card≤K → ¬Observes (row s) (fun _ => true) n := by
  classical
  have no (s : Finset Int) : ¬Realizes (row s) (fun _ => true) := by
    intro h
    have nonzero : ∃ i, row s i=true := ⟨0,h 0⟩
    exact Rule30FiniteConfigs.no_column_eventually_constant_finite (row_is_finite s) nonzero 0
      ⟨0,true,fun t _ => h t⟩
  obtain ⟨n,stop⟩ := optimal_ancestor_isolation (fun _ => false) (fun _ => true) K (fun s _ => no s)
  exact ⟨n,fun s size obs => no s (stop s size obs).1⟩

end Rule30Submission.Ancestors
