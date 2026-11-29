import PullbackStrip
import ReservoirCount

namespace Rule30Submission.WidthCounts
open Rule30Submission.PullbackStrip Rule30Submission.ReservoirCount

/-- A finite eastern word supplies sites 1,...,k in the strip convention. -/
private def row {k : Nat} (w : Word k) : Nat→Bool
  | 0 => false
  | j+1 => if h:j<k then w ⟨j,h⟩ else false

noncomputable def bad (good : Stream→Prop) (c : Stream) (k : Nat) : Finset (Word k) := by
  classical exact Finset.univ.filter (fun w=>¬Forces good c k (row w))

/-- Adding known eastern sites does not invalidate a certificate on the
    same drive and at the same initial time. The larger strip admits fewer
    paths; the observed center mask itself is the same on a restricted path. -/
theorem inherit_forcing (good : Stream→Prop) (c : Stream) (k K : Nat) (le_ : k≤K)
    (w : Word K) (cert : Forces good c k (row (shorten le_ w))) :
    Forces good c K (row w) := by
  intro u path start
  apply cert u
  · simpa only [Nat.zero_add] using restrict c K k 0 le_ u path
  · intro j pos small
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt pos)
    rw [start _ pos (small.trans le_)]
    simp only [row,dite_eq_left (show n<K by omega),dite_eq_left (show n<k by omega),shorten]

/-- The initial prefixes of nonforcing words form a tree. -/
theorem project (good : Stream→Prop) (c : Stream) {k K : Nat} (le_ : k≤K)
    {w : Word K} (hw : w∈bad good c K) : shorten le_ w∈bad good c k := by
  classical
  simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and] at hw ⊢
  exact fun cert=>hw (inherit_forcing good c k K le_ w cert)

theorem count_step (good : Stream→Prop) (c : Stream) (k : Nat) :
    (bad good c (k+1)).card ≤ 2*(bad good c k).card := by
  classical
  let f (w : ↥(bad good c (k+1))) : Bool × ↥(bad good c k) :=
    (w.val (Fin.last k),⟨shorten (by omega) w.val,project good c (by omega) w.property⟩)
  have inj : Function.Injective f := by
    intro u v same
    have edge_ : u.val (Fin.last k)=v.val (Fin.last k) := congrArg Prod.fst same
    have eqn : shorten (by omega : k≤k+1) u.val=shorten (by omega : k≤k+1) v.val :=
      congrArg (fun p=>p.2.val) same
    apply Subtype.ext
    funext i
    by_cases last : i.val=k
    · have ix : i=Fin.last k := Fin.ext last
      simpa only [ix] using edge_
    · exact congrFun eqn ⟨i.val,by omega⟩
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective f inj

/-- Cross-multiplication form of monotonicity of the surviving fraction.
    The absolute number can still grow by a factor of two at each step. -/
theorem fraction (good : Stream→Prop) (c : Stream) (k d : Nat) :
    (bad good c (k+d)).card*2^k ≤ (bad good c k).card*2^(k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k+(d+1)=(k+d)+1 by omega,pow_succ]
    calc
      _ ≤ 2*(bad good c (k+d)).card*2^k :=
        Nat.mul_le_mul_right _ (count_step good c (k+d))
      _ = 2*((bad good c (k+d)).card*2^k) := Nat.mul_assoc ..
      _ ≤ 2*((bad good c k).card*2^(k+d)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private def mark {k : Nat} (p : Option (Fin k)) (i : Fin k) := decide (p=some i)

/-- Abstract control: the binary words containing at most one black bit. -/
def oneHot (k : Nat) : Finset (Word k) := Finset.univ.image mark

private theorem distinct (k : Nat) : Function.Injective (@mark k) := by
  rintro ( _|i ) ( _|j ) same
  · rfl
  · simpa [mark] using congrFun same j
  · simpa [mark] using congrFun same i
  · have e:=congrFun same j
    simpa [mark] using e

theorem oneHot_count (k : Nat) : (oneHot k).card=k+1 := by
  simp [oneHot,Finset.card_image_of_injective _ (distinct k)]

theorem oneHot_project {k K : Nat} (le_ : k≤K) {w : Word K} (hw : w∈oneHot K) :
    shorten le_ w∈oneHot k := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hw
  cases p with
  | none =>
    exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,rfl⟩
  | some i =>
    by_cases small : i.val<k
    · refine Finset.mem_image.mpr ⟨some ⟨i.val,small⟩,Finset.mem_univ _,?_⟩
      funext j
      simp [mark,shorten,Fin.ext_iff]
    · refine Finset.mem_image.mpr ⟨none,Finset.mem_univ _,?_⟩
      funext j
      simp [mark,shorten,Fin.ext_iff,show i.val≠j.val by omega]

/-- The fraction of one-hot words tends to zero: after an explicit cutoff
    it is at most 1/M for every M>0, expressed without real division. -/
theorem oneHot_sparse (M k : Nat) (large : M+4≤k) : M*(oneHot k).card≤2^k := by
  have sq (t : Nat) : (4+t)^2 ≤ 2^(4+t) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show 4+(t+1)=(4+t)+1 by omega,pow_succ (2:Nat) (4+t)]
      nlinarith [Nat.zero_le (t*t)]
  rw [oneHot_count]
  have base:=sq (k-4)
  rw [show 4+(k-4)=k by omega] at base
  have m:=Nat.mul_le_mul_right (k+1) (show M+1≤k by omega)
  nlinarith

/-- Yet this prefix-closed tree misses the absolute counting threshold at
    every sampled width, for every positive stride P. -/
theorem oneHot_large (n P : Nat) (pos : 0<P) : n<(oneHot (1+n*P)).card := by
  rw [oneHot_count]
  have h:=Nat.mul_le_mul_left n (show 1≤P from pos)
  omega

end Rule30Submission.WidthCounts
