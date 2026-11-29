import RichImage

namespace Rule30Submission.RichReturn
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen
open Rule30Submission ReservoirBranch ReservoirCount

/-- Eastern prefix on a specified phase sample of the actual singleton. -/
def word (N P k a : Nat) := ReservoirBranch.prefix k (N+a*P)

private theorem project {N P k K i j : Nat} (le : K≤k) (eq : word N P k i = word N P k j) :
    word N P K i = word N P K j := by
  funext x
  exact congrFun eq ⟨x.val,by omega⟩

/-- Every late part of the orbit has a fork starting at two marked phase
samples. A mark reads K sites, and every H+1 phase samples contain one. -/
theorem split (N P K H k : Nat) (pos : 0<P) (hk : 0<k) (cap : K≤k)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) (mark : Word K → Prop)
    (visits : ∀ a, ∃ m, a≤m ∧ m≤a+H ∧ mark (word N P K m)) (A : Nat) :
    ∃ i≥A, ∃ j≥A, mark (word N P K i) ∧ mark (word N P K j) ∧
      word N P k i = word N P k j ∧
      word N P (k+(H+1)*P) i ≠ word N P (k+(H+1)*P) j := by
  classical
  let age a := N+a*P
  let W := k+(H+1)*P
  have clock (i j s : Nat) : cell (age i+s) 0=cell (age j+s) 0 := by
    have a := periodic_mul (f:=fun t=>cell t 0) period i (N+s) (by omega)
    have b := periodic_mul (f:=fun t=>cell t 0) period j (N+s) (by omega)
    dsimp [age]; rw [show N+i*P+s=N+s+i*P by omega,show N+j*P+s=N+s+j*P by omega,a,b]
  by_contra! unique
  have wide (i j : Nat) (ai : A≤ i) (aj : A≤ j) (mi : mark (word N P K i))
      (mj : mark (word N P K j)) (eq : word N P k i = word N P k j) :
      word N P W i = word N P W j := unique i ai j aj mi mj eq
  -- A common marked return can be selected in the first trajectory and
  -- transported through the common eastern triangle to the second one.
  have follows (s : Nat) (i j : Nat) (ai : A≤ i) (aj : A≤ j)
      (mi : mark (word N P K i)) (mj : mark (word N P K j))
      (eq : word N P k i=word N P k j) :
      cell (age i+s) 1 = cell (age j+s) 1 := by
    induction s using Nat.strong_induction_on generalizing i j with
    | h s ih =>
      have same := wide i j ai aj mi mj eq
      obtain ⟨m,after,before,marked⟩ := visits (i+1)
      let q := m-i
      have gt : 0<q := by dsimp [q]; omega
      have step_ : q*P≤(H+1)*P := Nat.mul_le_mul_right P (by dsimp [q]; omega)
      have lap : 0<q*P := Nat.mul_pos gt pos
      have tri := ReservoirBranch.triangle (age i) (age j) W (clock i j) same
      by_cases close : s<q*P
      · exact tri s 1 (by dsimp [W]; omega)
      have shift (a : Nat) : age (a+q) = age a + q*P := by simp [age,Nat.add_mul,Nat.add_assoc]
      have next : word N P k (i+q)=word N P k (j+q) := by
        funext x
        change cell (age (i+q)) ((x.val+1:Nat):Int) = cell (age (j+q)) ((x.val+1:Nat):Int)
        rw [shift,shift]
        exact tri (q*P) (x.val+1) (by dsimp [W]; omega)
      have mi' : mark (word N P K (i+q)) := by
        simpa only [show i+q=m by dsimp [q]; omega] using marked
      have mj' : mark (word N P K (j+q)) := project cap next ▸ mi'
      have later := ih (s-q*P) (by omega) (i+q) (j+q) (by omega) (by omega) mi' mj' next
      simpa only [shift,Nat.add_assoc,show q*P+(s-q*P)=s by omega] using later
  choose pick lo hi good using visits
  let idx (n : Nat) := pick (A+n*(H+1))
  have order : StrictMono idx := strictMono_nat_of_lt_succ (by
    intro n
    have e := hi (A+n*(H+1))
    have f := lo (A+(n+1)*(H+1))
    dsimp [idx]; rw [Nat.succ_mul] at f ⊢; omega)
  let observed (n : Nat) := word N P k (idx n)
  obtain ⟨a,b,ne,same⟩ := Finite.exists_ne_map_eq_of_infinite observed
  have overcome (i j : Nat) (lt : i<j) (same' : observed i=observed j) : False := by
    have step_ := Nat.mul_lt_mul_of_pos_right (order lt) pos
    have older : age (idx i)<age (idx j) := by dsimp [age]; omega
    apply window_jen older (fun s _ => clock _ _ s)
    intro s _
    have ha : A≤ idx i := by have := lo (A+i*(H+1)); dsimp [idx]; omega
    have hb : A≤ idx j := by have := lo (A+j*(H+1)); dsimp [idx]; omega
    have east := follows s _ _ ha hb (good _) (good _) same'
    simp only [orCol,Int.reduceAdd,clock (idx i) (idx j) s,east]
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact overcome a b lt same
  · exact overcome b a lt same.symm

/-- Words recurring unboundedly often specifically at marked phase samples. -/
def Repeats (N P K : Nat) (mark : Word K → Prop) (k : Nat) (w : Word k) :=
  ∀ A, ∃ i≥A, mark (word N P K i) ∧ word N P k i = w

noncomputable def language (N P K : Nat) (mark : Word K → Prop) (k : Nat) :
    Finset (Word k) := by classical exact Finset.univ.filter (Repeats N P K mark k)

private theorem frequent {α : Type} [Fintype α] (f : Nat → α) :
    ∃ x, ∀ A, ∃ i≥A, f i = x := by
  classical
  by_contra! absent
  choose cut clear_ using absent
  let B := Finset.univ.sup cut
  exact clear_ (f B) B (Finset.le_sup (f:=cut) (Finset.mem_univ _)) rfl

/-- Two fixed, distinct marked extensions having the same complete k-site
prefix each recur cofinally on the prescribed physical phase. -/
theorem recurrent_split (N P K H k : Nat) (pos : 0<P) (hk : 0<k) (cap : K≤k)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) (mark : Word K → Prop)
    (visits : ∀ a, ∃ m, a≤m ∧ m≤a+H ∧ mark (word N P K m)) :
    ∃ u v : Word (k+(H+1)*P), u≠v ∧ shorten (by omega : k ≤ k+(H+1)*P) u =
      shorten (by omega : k ≤ k+(H+1)*P) v ∧
      Repeats N P K mark _ u ∧ Repeats N P K mark _ v := by
  let W := k+(H+1)*P
  choose a ha b hb markedA markedB same ne using split N P K H k pos hk cap period mark visits
  let f n := (word N P W (a n), word N P W (b n))
  obtain ⟨⟨u,v⟩,recur⟩ := frequent f
  obtain ⟨n,_,eq⟩ := recur 0
  have eu : word N P W (a n)=u := congrArg Prod.fst eq
  have ev : word N P W (b n)=v := congrArg Prod.snd eq
  refine ⟨u,v,eu ▸ ev ▸ ne n,?_,?_,?_⟩
  · rw [←eu,←ev]; exact same n
  · intro A
    obtain ⟨m,high,eqv⟩:=recur A
    exact ⟨a m,high.trans (ha m),markedA m,congrArg Prod.fst eqv⟩
  · intro A
    obtain ⟨m,high,eqv⟩:=recur A
    exact ⟨b m,high.trans (hb m),markedB m,congrArg Prod.snd eqv⟩

private theorem mem_language {N P K k : Nat} {mark : Word K→Prop} {w : Word k} :
    w∈language N P K mark k ↔ Repeats N P K mark k w := by classical simp [language]

/-- At every eligible width the number of recurring marked words strictly
increases within a fixed number of extra spatial sites. -/
theorem count_step (N P K H k : Nat) (pos : 0<P) (hk : 0<k) (cap : K≤k)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) (mark : Word K → Prop)
    (visits : ∀ a, ∃ m, a≤m ∧ m≤a+H ∧ mark (word N P K m)) :
    (language N P K mark k).card < (language N P K mark (k+(H+1)*P)).card := by
  classical
  let W := k+(H+1)*P
  have le : k≤W := by dsimp [W]; omega
  let drop (v : ↥(language N P K mark W)) : ↥(language N P K mark k) :=
    ⟨shorten le v.val,mem_language.mpr (by
      intro A
      obtain ⟨i,hi,marked,eq⟩ := mem_language.mp v.property A
      exact ⟨i,hi,marked,congrArg (shorten le) eq⟩)⟩
  have onto : Function.Surjective drop := by
    intro u
    choose a ha marked seen using mem_language.mp u.property
    obtain ⟨v,many⟩:=frequent (fun n=>word N P W (a n))
    have hv : Repeats N P K mark W v := by
      intro A
      obtain ⟨n,late,eq⟩:=many A
      exact ⟨a n,late.trans (ha n),marked n,eq⟩
    obtain ⟨n,_,eq⟩:=many 0
    refine ⟨⟨v,mem_language.mpr hv⟩,Subtype.ext ?_⟩
    change shorten le v=u.val
    rw [←eq]
    exact seen n
  have collision : ¬ Function.Injective drop := by
    intro inj
    obtain ⟨u,v,ne,short,hu,hv⟩ := recurrent_split N P K H k pos hk cap period mark visits
    let x : ↥(language N P K mark W) := ⟨u,mem_language.mpr hu⟩
    let y : ↥(language N P K mark W) := ⟨v,mem_language.mpr hv⟩
    exact ne (congrArg Subtype.val (inj (show drop x = drop y from Subtype.ext short)))
  simpa [Fintype.card_coe] using Fintype.card_lt_of_surjective_not_injective drop onto collision

/-- A linear lower bound inside the marked language itself, relative to its
actual number of k-site words. -/
theorem growth (N P K H k n : Nat) (pos : 0<P) (hk : 0<k) (cap : K≤k)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) (mark : Word K → Prop)
    (visits : ∀ a, ∃ m, a≤m ∧ m≤a+H ∧ mark (word N P K m)) :
    (language N P K mark k).card+n ≤
      (language N P K mark (k+n*((H+1)*P))).card := by
  induction n with
  | zero =>
    rw [show k+0*((H+1)*P)=k by omega,Nat.add_zero]
  | succ n ih =>
    have step_ := count_step N P K H (k+n*((H+1)*P)) pos (by omega) (by omega)
      period mark visits
    rw [Nat.succ_mul,show k+(n*((H+1)*P)+(H+1)*P)=(k+n*((H+1)*P))+(H+1)*P by omega]
    omega

/-- The induced-return language for a population threshold is exactly the
recurrent population language counted by the bounded-delay projection. -/
private theorem same_language (N P K b k : Nat) (le : K≤k) :
    language N P K (RichImage.popMark K K b) k = RichImage.rich N P k K b := by
  classical
  ext w
  rw [mem_language]
  change Repeats N P K (RichImage.popMark K K b) k w ↔
    w∈(reservoir (ReservoirPhase.rows N P) k).filter (RichImage.popMark k K b)
  rw [Finset.mem_filter]
  constructor
  · intro often
    let h : recurs (ReservoirPhase.rows N P) k w := fun A => by
      obtain ⟨i,hi,_,eq⟩:=often A
      exact ⟨i,hi,eq⟩
    obtain ⟨i,_,mark,eq⟩:=often 0
    refine ⟨by simpa [reservoir] using h, (RichImage.popMark_truncate le w).mpr ?_⟩
    rwa [←eq]
  · rintro ⟨frequent_,mark⟩ A
    have h : recurs (ReservoirPhase.rows N P) k w := by simpa [reservoir] using frequent_
    obtain ⟨i,hi,eq⟩:=h A
    refine ⟨i,hi,?_,eq⟩
    have m := (RichImage.popMark_truncate le w).mp mark
    rw [←eq] at m
    exact m

/-- For any fixed population requirement, all sufficiently wide recurring
rich-prefix counts on the actual specified phase increase by at least one
per (H+1)P newly exposed sites. The same K,H work at every starting width. -/
theorem rich_growth (N P b : Nat) (positive : 0<P)
    (period : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ K H : Nat, ∀ k, 0<k → K≤k → ∀ n,
      (RichImage.rich N P k K b).card+n ≤
        (RichImage.rich N P (k+n*((H+1)*P)) K b).card := by
  obtain ⟨K,H,good⟩:=RichImage.marked_often N P b positive period
  refine ⟨K,H,?_⟩
  intro k hk le n
  have g := growth N P K H k n positive hk le period (RichImage.popMark K K b) (good K (le_refl _))
  rwa [same_language N P K b k le,same_language N P K b _ (by omega)] at g

end Rule30Submission.RichReturn
