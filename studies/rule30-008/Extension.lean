import Base007

namespace Rule30Submission.SourceGraph
open Rule30Submission.GlobalRank
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30Diagonals
open scoped BigOperators

def age (i : ℕ) := 2^i+18
def entry (i j b : ℕ) := cone (2^j) (age i) 0 + cone (2^b) (age i) 0
def diag (i b : ℕ) := entry i i b

theorem restrict_indices {N k : ℕ} (e : Fin N → ℕ) (s : Fin k → Fin N) (b : ℕ) :
    (coneMatrix e b).submatrix s s=coneMatrix (e ∘ s) b := rfl

private theorem twice (x : F) : x+x=0 := CharTwo.add_self_eq_zero _
private theorem binary (x : F) : x=0 ∨ x=1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem change_reference (i j b : ℕ) : entry i j b=diag i j + diag i b := by
  have id (a x y : F) : x+y=(a+x)+(a+y) := by
    rw [add_add_add_comm,twice,zero_add]
  exact id _ _ _

theorem upward_edge_zero (i j b : ℕ) (arrow : entry i j b≠0) : diag i j=0 ∨ diag i b=0 := by
  by_contra! h
  rw [change_reference,(binary _).resolve_left h.1,(binary _).resolve_left h.2,twice] at arrow
  exact arrow rfl

/-- Every singular selection yields a singleton at the same or a selected reference. -/
theorem singular_extract {N : ℕ} (e : Fin N → ℕ) (b : ℕ) (low : (coneMatrix e b).rank<N) :
    (∃ i, diag (e i) b=0) ∨ ∃ i j : Fin N, i<j ∧ diag (e i) (e j)=0 := by
  by_contra! no
  let A := coneMatrix e b
  have ones (i : Fin N) : A i i=1 := (binary _).resolve_left (no.1 i)
  have tri : A.IsLowerTriangular := by
    intro i j hij
    have lt : i<j := hij
    change entry (e i) (e j) b=0
    rw [change_reference,(binary _).resolve_left (no.2 i j lt),(binary _).resolve_left (no.1 i),twice]
  have det : A.det=1 := by rw [Matrix.det_of_isLowerTriangular _ tri]; simp [ones]
  have full : A.rank=N := by simpa using Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det _).mpr (det ▸ isUnit_one))
  exact (Nat.ne_of_lt low) full

/-- A chordless cycle has unit diagonal and one off-diagonal successor in each row.
Its all-ones vector lies in the kernel of its principal submatrix. -/
theorem induced_cycle_singular {k : ℕ} (hk : 0<k) (A : Matrix (Fin k) (Fin k) F)
    (next : Fin k → Fin k) (_ne : ∀ i, next i≠i)
    (rows : ∀ i j, A i j=(if j=i then 1 else 0)+(if j=next i then 1 else 0)) : A.det=0 := by
  classical
  by_contra h
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have ker : A.mulVec (fun _ => 1)=A.mulVec 0 := by
    ext i
    simp [Matrix.mulVec,dotProduct,rows,Finset.sum_add_distrib,twice]
  have bad := congrFun (inj ker) (⟨0,hk⟩ : Fin k)
  exact one_ne_zero bad

private theorem lin_join (n m : ℕ) (v : Row) : lin (n+m) v=lin m (lin n v) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (linearAt 1) ih

private theorem cone_join (a b t : ℕ) : cone (a+b) t =
    fun x => lin b (cone a t) x + cone b (t+a) x := by
  induction b with
  | zero => funext x; simp [lin,cone]
  | succ b ih =>
    funext x
    change linearAt 1 (cone (a+b) t) x + bond (t+(a+b)) x = _
    rw [ih]
    simp only [lin,cone,linearAt]
    ring

def Bounded (v : Row) (r : ℕ) := ∀ x : ℤ, x < -(r:ℤ) ∨ (r:ℤ)<x → v x=0

private theorem row_bound (t : ℕ) : Bounded (U t) t := by
  rintro x (h|h)
  · simp [U,bit,cell_eq_false_of_lt _ _ h]
  · simp [U,bit,cell_eq_false_of_gt _ _ h]

private theorem lin_bound {v : Row} {r : ℕ} (h : Bounded v r) (n : ℕ) : Bounded (lin n v) (r+n) := by
  induction n with
  | zero => simpa [lin] using h
  | succ n ih =>
    intro x off
    change lin n v (x-1)+lin n v x+lin n v (x+1)=0
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega),add_zero,add_zero]

private theorem cone_bound (t n : ℕ) : Bounded (cone n t) (t+n) := by
  intro x off
  have h := congrFun (duhamel n t) x
  change U (t+n) x=lin n (U t) x+cone n t x at h
  rw [row_bound _ x off,lin_bound (row_bound t) n x off,zero_add] at h
  exact h.symm

/-- The Rule 150 kernel after three q-tick blocks has taps only at 0, ±2q, ±3q. -/
theorem triple_kernel (m : ℕ) (v : Row) :
    let q : ℕ := 2^m
    lin (3*q) v 0 = v 0+v (-2*(q:ℤ))+v (2*(q:ℤ))+v (-3*(q:ℤ))+v (3*(q:ℤ)) := by
  dsimp only
  rw [show 3*2^m=2^m+2^(m+1) by rw [pow_succ]; omega,lin_join,linear_dyadic,linear_dyadic]
  simp only [linearAt,zero_sub,zero_add,pow_succ,Nat.cast_mul,Nat.cast_ofNat]
  push_cast
  ring_nf
  simp [mul_two,twice]

private theorem three_hold (m : ℕ) (v : Row)
    (off : ∀ x : ℤ, x  ≤  -3*(2^m:ℕ) ∨ 3*(2^m:ℕ) ≤ x → v x=0)
    (ends : v (-2*(2^m:ℕ):ℤ)=0 ∧ v (2*(2^m:ℕ):ℤ)=0) : lin (3*2^m) v 0=v 0 := by
  rw [triple_kernel,ends.1,ends.2,off _ (Or.inl le_rfl),off _ (Or.inr le_rfl)]
  simp

/-- Group the linear time evolution in strides 3q,12q,48q,... .
Only the initial stride can see sites at distance 2q. -/
theorem even_gap_hold (m h : ℕ) (v : Row)
    (off : ∀ x : ℤ, x  ≤  -3*(2^m:ℕ) ∨ 3*(2^m:ℕ) ≤ x → v x=0)
    (ends : v (-2*(2^m:ℕ):ℤ)=0 ∧ v (2*(2^m:ℕ):ℤ)=0) :
    lin (2^(m+2*h)-2^m) v 0=v 0 := by
  induction h generalizing m v with
  | zero => simp [lin]
  | succ h ih =>
    have scale : 2^(m+2)=4*2^m := by ring
    have pos : 0<2^m := by positivity
    have ge := Nat.pow_le_pow_right (by decide : 0<2) (show m+2  ≤  m+2+2*h by omega)
    have step : 2^(m+2*(h+1))-2^m=3*2^m+(2^(m+2+2*h)-2^(m+2)) := by
      rw [show m+2*(h+1)=m+2+2*h by omega]; omega
    have vb : Bounded v (3*2^m) := fun x hx => off x (by omega)
    have after := lin_bound vb (3*2^m)
    rw [step,lin_join,ih (m+2) (lin (3*2^m) v) (fun x hx => after x (by omega))
        ⟨after _ (by omega),after _ (by omega)⟩,three_hold m v off ends]

private theorem dyadic_step (j t : ℕ) (x : ℤ) :
    U (t+2^j) x=linearAt (2^j) (U t) x+cone (2^j) t x := by
  exact (congrFun (duhamel (2^j) t) x).trans (congrArg (fun v : Row => v x+cone (2^j) t x) (linear_dyadic j _))

/-- The first future bond block has zero propagated source at both extreme taps.
On the diagonal this uses the actual west and east depth-18 bits at two successive scales. -/
theorem extreme_taps_vanish (i j : ℕ) (hi : 8 ≤ i) (ij : i ≤ j) :
    let q : ℕ := 2^j
    cone q (age i) (-2*(q:ℤ))=0 ∧ cone q (age i) (2*(q:ℤ))=0 := by
  dsimp only
  have big : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0<2) hi
  rcases eq_or_lt_of_le ij with rfl|lt
  · let q := 2^i
    have step : 2^(i+1)=2*q := by dsimp [q]; rw [pow_succ,Nat.mul_comm]
    have time : age i+q=age (i+1) := by unfold age; rw [step]; dsimp [q]; omega
    obtain ⟨west,east,_⟩ := actual_spatial_pivots i hi
    obtain ⟨west',east',_⟩ := actual_spatial_pivots (i+1) (by omega)
    change U (age i) (-(q:ℤ))=1 at west
    change U (age i) q=0 at east
    change U (age (i+1)) (-(2^(i+1):ℕ):ℤ)=1 at west'
    change U (age (i+1)) (2^(i+1):ℕ)=0 at east'
    rw [step] at west' east'
    push_cast at west' east'
    have large : 256 ≤ q := big
    have bound := row_bound (age i)
    have solve (x : ℤ) (expected : F) (prev : linearAt q (U (age i)) x=expected)
        (post : U (age (i+1)) x=expected) : cone q (age i) x=0 := by
      have eq := dyadic_step i (age i) x
      change U (age i+q) x=linearAt q (U (age i)) x+cone q (age i) x at eq
      rw [time,prev,post] at eq
      exact add_left_cancel (show expected+cone q (age i) x=expected+0 by rw [←eq,add_zero])
    constructor
    · apply solve _ 1 _ (by rw [show -2*(q:ℤ)= -(2*(q:ℤ)) by ring]; exact west')
      unfold linearAt
      have a : age i=q+18 := rfl
      rw [bound _ (by omega),bound (-2*(q:ℤ)) (by omega),show -2*(q:ℤ)+(q:ℤ)= -(q:ℤ) by ring,west,zero_add,zero_add]
    · apply solve _ 0 _ east'
      unfold linearAt
      have a : age i=q+18 := rfl
      rw [show 2*(q:ℤ)-(q:ℤ)=q by ring,east,bound (2*(q:ℤ)) (by omega),bound _ (by omega),zero_add,zero_add]
  · have scale := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega)
    rw [pow_succ] at scale
    have a : age i=2^i+18 := rfl
    have bound := cone_bound (age i) (2^j)
    exact ⟨bound _ (by omega),bound _ (by omega)⟩

/-- A contrast on the entire upper triangle is precisely one late source cone
when the reference exponent is an even number of rungs higher. -/
theorem late_cone_identity (i j h : ℕ) (hi : 8 ≤ i) (ij : i ≤ j) :
    entry i j (j+2*h) = cone (2^(j+2*h)-2^j) (age i+2^j) 0 := by
  let q := 2^j
  let len := 2^(j+2*h)-q
  have ge := Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ j+2*h by omega)
  have size : 2^(j+2*h)=q+len := by dsimp [q,len]; omega
  have big : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0<2) hi
  have large : 2^i ≤ q := Nat.pow_le_pow_right (by decide : 0<2) ij
  have radius : age i+q<3*q := by unfold age; omega
  have sup := cone_bound (age i) q
  have rad : (↑(age i+q):ℤ)<3*(q:ℤ) := by exact_mod_cast radius
  have cutoff (x : ℤ) (hx : x ≤ -3*(q:ℤ) ∨ 3*(q:ℤ) ≤ x) := sup x (by omega)
  have keep := even_gap_hold j h (cone q (age i)) (fun x hx => cutoff x (by
    rcases hx with left|right
    · exact Or.inl left
    · apply Or.inr; exact_mod_cast right))
    (extreme_taps_vanish i j hi ij)
  change cone q (age i) 0+cone (2^(j+2*h)) (age i) 0=cone len (age i+q) 0
  rw [size,cone_join]
  change cone q (age i) 0+(lin len (cone q (age i)) 0+cone len (age i+q) 0)=_
  rw [show lin len (cone q (age i)) 0=cone q (age i) 0 from keep,←add_assoc,twice,zero_add]

def shell (i j h : ℕ) := cone (2^(j+2*h)-2^j) (age i+2^j) 0

theorem odd_upper_shell_extract (i j h : ℕ) (hi : 8 ≤ i) (ij : i<j) (odd : shell i j h≠0) :
    diag i j=0 ∨ diag i (j+2*h)=0 :=
  upward_edge_zero i j _ (fun zero => odd ((late_cone_identity i j h hi ij.le).symm.trans zero))

theorem singleton_rank_zero (i b : ℕ) (z : diag i b=0) :
    (coneMatrix (fun _ : Fin 1 => i) b).rank=0 := by
  have eq : coneMatrix (fun _ : Fin 1 => i) b=0 := Matrix.ext fun _ _ => z
  rw [eq,Matrix.rank_zero]

/-- An actual zero diagonal or odd strict-upper late shell produces a same-class
singleton witness. The residue itself is unrestricted. -/
theorem problem1_of_shell_violation
    (found : ∀ M d : ℕ, 0<d → ∃ i j h : ℕ, 8 ≤ i ∧ M ≤ i ∧ i ≤ j ∧ 0<h ∧
      d ∣ j-i ∧ d ∣ 2*h ∧ ((i=j ∧ shell i j h=0) ∨ (i<j ∧ shell i j h≠0))) :
    Rule30Prize.Problem1 := by
  apply problem1_of_subsequence_cone_defects
  intro M d hd
  obtain ⟨i,j,h,hi,late,ij,pos,dij,dh,hit⟩ := found M d hd
  have witness : ∃ b>i, d ∣ b-i ∧ diag i b=0 := by
    have div : d ∣ j+2*h-i := by rw [show j+2*h-i=(j-i)+2*h by omega]; exact dvd_add dij dh
    rcases hit with ⟨rfl,z⟩|⟨lt,odd⟩
    · exact ⟨_,by omega,div,(late_cone_identity i i h hi le_rfl).trans z⟩
    · rcases odd_upper_shell_extract i j h hi lt odd with z|z
      · exact ⟨j,lt,dij,z⟩
      · exact ⟨_,by omega,div,z⟩
  obtain ⟨b,above,div,z⟩ := witness
  refine ⟨1,fun _ => i,b,?_,fun _ => ⟨hi,above,late,div⟩,?_⟩
  · intro x y xy; exact False.elim (by omega)
  · rw [singleton_rank_zero i b z]; decide

/-- A fixed arithmetic progression has no zero-diagonal certificate exactly
when the disjoint source slabs in each pivot row are odd first, then even. -/
theorem shell_pattern (s h : ℕ) (hs : 8 ≤ s) (_hh : 0<h) :
    let e := fun n => s+2*h*n
    (∀ i j : ℕ, i<j → diag (e i) (e j)=1) ↔
    ∀ i j : ℕ, i ≤ j → shell (e i) (e j) h=if i=j then 1 else 0 := by
  let e := fun n => s+2*h*n
  have next (j : ℕ) : e (j+1)=e j+2*h := by dsimp [e]; ring
  have pair (i j : ℕ) (ij : i ≤ j) : shell (e i) (e j) h=
      diag (e i) (e j)+diag (e i) (e (j+1)) := by
    rw [next,←change_reference]
    exact (late_cone_identity (e i) (e j) h (by dsimp [e];omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ij) _)).symm
  have self (i : ℕ) : diag (e i) (e i)=0 := twice _
  change (∀ i j : ℕ, i<j → diag (e i) (e j)=1) ↔ _
  constructor
  · intro all i j ij
    change shell (e i) (e j) h=_
    rw [pair i j ij,all i (j+1) (by omega)]
    rcases eq_or_lt_of_le ij with rfl|lt
    · simp [self]
    · simp [all i j lt,lt.ne,twice]
  · intro slabs i j lt
    induction j with
    | zero => omega
    | succ j ih =>
      have le : i ≤ j := by omega
      have eq := slabs i j le
      change shell (e i) (e j) h=_ at eq
      rw [pair i j le] at eq
      rcases eq_or_lt_of_le le with rfl|lt'
      · simpa [self] using eq
      · rw [ite_eq_right lt'.ne,ih lt'] at eq
        exact add_left_cancel (show (1:F)+diag (e i) (e (j+1))=1+1 by rw [eq,twice])

def Arc {V : Type} (A : Matrix V V F) (u v : V) := u≠v ∧ A u v=1

def Closed {V : Type} (A : Matrix V V F) (k : ℕ) :=
  ∃ p : ℕ → V, p k=p 0 ∧ ∀ i<k, Arc A (p i) (p (i+1))

/-- A nonsuccessor chord in a cyclically listed directed cycle shortcuts it to
a strictly shorter positive closed walk, including a reversed two-edge cycle. -/
theorem shortest_forbids_chord {V : Type} (A : Matrix V V F) (p : ℕ → V) (k : ℕ)
    (period : ∀ t, p (t+k)=p t) (edges : ∀ t, Arc A (p t) (p (t+1)))
    (minimal : ∀ l, 0<l → l<k → ¬Closed A l)
    (t δ : ℕ) (skip : 1<δ) (inside : δ<k) : ¬Arc A (p t) (p (t+δ)) := by
  intro chord
  let path := fun n : ℕ => if n=0 then p t else p (t+δ+(n-1))
  apply minimal (k-δ+1) (by omega) (by omega)
  refine ⟨path,?_,?_⟩
  · simp only [path,ite_eq_right (show k-δ+1≠0 by omega),ite_eq_left rfl]
    rw [show t+δ+(k-δ+1-1)=t+k by omega,period]
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · simpa [path] using chord
    · simp only [path,ite_eq_right (by omega : n≠0),ite_eq_right (by omega : n+1≠0)]
      rw [show t+δ+(n+1-1)=t+δ+(n-1)+1 by omega]
      exact edges _

/-- Standard reflected Pascal (Rule 102) control, with its source measured
relative to the same Rule 150 linear background. -/
def oneSide : ℕ → Row → Row
  | 0,v => v
  | n+1,v => fun x => oneSide n v x+oneSide n v (x+1)

def pascal (t : ℕ) := oneSide t (fun x => if x=0 then 1 else 0)
def controlCone (n t : ℕ) (x : ℤ) := pascal (t+n) x + lin n (pascal t) x

private theorem oneSide_join (a b : ℕ) (v : Row) : oneSide (a+b) v=oneSide b (oneSide a v) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun w : Row => fun x => w x+w (x+1)) ih

private theorem oneSide_pow (m : ℕ) (v : Row) :
    oneSide (2^m) v=fun x => v x+v (x+(2^m:ℕ)) := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Nat.mul_two,oneSide_join,ih,ih]
    funext x
    simp only [Nat.cast_add]
    rw [show x+↑(2^m:ℕ)+↑(2^m:ℕ)=x+(↑(2^m:ℕ)+↑(2^m:ℕ)) by omega]
    generalize v x=a; generalize v (x+↑(2^m:ℕ))=b
    abel_nf
    simp [two_smul,twice]

private theorem pascal_edges (t : ℕ) : pascal t 0=1 ∧
    (∀ x : ℤ, x< -(t:ℤ) ∨ 0<x → pascal t x=0) := by
  induction t with
  | zero =>
    constructor
    · rfl
    · intro x hx; change (if x=0 then (1:F) else 0)=0; rw [ite_eq_right (by omega)]
  | succ t ih =>
    constructor
    · change pascal t 0+pascal t 1=1; rw [ih.1,ih.2 1 (Or.inr (by decide)),add_zero]
    · intro x hx; change pascal t x+pascal t (x+1)=0
      rw [ih.2 _ (by omega),ih.2 _ (by omega),add_zero]

theorem control_pivots (i j : ℕ) (hi : 8 ≤ i) (ij : i ≤ j) :
    pascal (age i) (-(2^j:ℕ):ℤ)=(if i=j then 1 else 0) ∧ pascal (age i) (2^j:ℕ)=0 := by
  have large : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0<2) hi
  have pos : 0<2^j := by positivity
  refine ⟨?_,(pascal_edges _).2 _ (Or.inr (by exact_mod_cast pos))⟩
  rcases eq_or_lt_of_le ij with rfl|lt
  · have split : pascal (age i)=oneSide (2^i) (pascal 18) := by
      unfold age pascal; rw [Nat.add_comm (2^i) 18,oneSide_join]
    rw [split,oneSide_pow,ite_eq_left rfl]
    simp only [neg_add_cancel]
    rw [(pascal_edges 18).2 _ (by omega),(pascal_edges 18).1,zero_add]
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ j by omega)
    rw [pow_succ] at bound
    rw [ite_eq_right lt.ne,(pascal_edges _).2 _ (by unfold age;omega)]

/-- The control's actual forcing relative to Rule 150 is one translated cell. -/
theorem control_forcing (n t : ℕ) (x : ℤ) : controlCone (n+1) t x=
    linearAt 1 (controlCone n t) x+pascal (t+n) (x-1) := by
  simp only [controlCone,Nat.add_succ,lin,linearAt]
  change (pascal (t+n) x+pascal (t+n) (x+1))+_=_
  abel_nf
  simp [two_smul,twice]

/-- Actual Rule 102 shares the depth-18 pivot geometry and has no singular
selection, in every residue class, with the same definition of source contrast. -/
theorem control_upper (i j b : ℕ) (hi : 8 ≤ i) (ij : i ≤ j) (jb : j<b) :
    controlCone (2^j) (age i) 0+controlCone (2^b) (age i) 0=if i=j then 1 else 0 := by
  have value (n : ℕ) (hn : i ≤ n) : controlCone (2^n) (age i) 0=if i=n then 1 else 0 := by
    obtain ⟨west,east⟩ := control_pivots i n hi hn
    rw [controlCone,(pascal_edges _).1,linear_dyadic]
    simp only [linearAt,zero_sub,zero_add,west,east,(pascal_edges _).1,add_zero]
    rw [←add_assoc,add_comm 1,add_assoc,twice,add_zero]
  rw [value j ij,value b (by omega),ite_eq_right (by omega : i≠b),add_zero]

/-- A shortest directed cycle, in cyclic order, gives a singular principal
submatrix at the original fixed reference. Noncycle vertices are discarded. -/
theorem shortest_principal {V : Type} (A : Matrix V V F) {k : ℕ} (hk : 1<k)
    (v : Fin k ↪ V) (p : ℕ → V) (lists : ∀ i : Fin k, p i=v i)
    (period : ∀ t, p (t+k)=p t) (edges : ∀ t, Arc A (p t) (p (t+1)))
    (minimal : ∀ l, 0<l → l<k → ¬Closed A l) (ones : ∀ i, A (v i) (v i)=1) :
    (A.submatrix v v).det=0 := by
  classical
  let next := fun i : Fin k => (⟨if i.val+1<k then i.val+1 else 0,by split <;> omega⟩ : Fin k)
  have advance (i : Fin k) : p (i.val+1)=v (next i) := by
    rw [←lists]
    change p (i.val+1)=p (if i.val+1<k then i.val+1 else 0)
    split
    · rfl
    · simpa only [show i.val+1=0+k by omega] using period 0
  have nofix (i : Fin k) : next i≠i := by
    intro eq
    exact (edges i.val).1 ((lists i).trans ((congrArg v eq).symm.trans (advance i).symm))
  apply induced_cycle_singular (by omega) _ next nofix
  intro i j
  change A (v i) (v j)=_
  by_cases self : j=i
  · subst j; simp [ones,(nofix i).symm]
  by_cases succ : j=next i
  · subst j
    simpa [nofix,←lists i,←advance] using (edges i.val).2
  simp only [ite_eq_right self,ite_eq_right succ,add_zero]
  apply Or.resolve_right (binary _)
  intro edge
  let δ := if i.val<j.val then j.val-i.val else j.val+k-i.val
  have dpos : 0<δ := by have ne : i.val≠j.val := fun eq => self (Fin.ext eq.symm); dsimp [δ]; split <;> omega
  have dlt : δ<k := by
    have ne : i.val≠j.val := fun eq => self (Fin.ext eq.symm)
    dsimp [δ]; split <;> omega
  have jump : p (i.val+δ)=v j := by
    dsimp [δ]; split
    · next h => rw [show i.val+(j.val-i.val)=j.val by omega,lists]
    · next h => rw [show i.val+(j.val+k-i.val)=j.val+k by omega,period,lists]
  have skip : 1<δ := by
    by_contra! tiny
    have eq := v.injective ((jump.symm.trans (by rw [show δ=1 by omega,advance])))
    exact succ eq
  apply shortest_forbids_chord A p k period edges minimal i δ skip dlt
  rw [jump,lists]
  exact ⟨fun h => self (v.injective h).symm,edge⟩

private theorem diag_read (i b : ℕ) (hi : 8 ≤ i) (lt : i<b) :
    diag i b=1+(C (age i+2^i)+C (age i+2^b)) := by
  obtain ⟨w,e,rest⟩ := actual_spatial_pivots i hi
  obtain ⟨w',e'⟩ := rest b lt
  have atPivot := dyadic_flux i (age i)
  have atRef := dyadic_flux b (age i)
  unfold flux at atPivot atRef
  change U (age i) (-↑(2^i:ℕ))=1 at w
  change U (age i) ↑(2^i:ℕ)=0 at e
  change U (age i) (-↑(2^b:ℕ))=0 at w'
  change U (age i) ↑(2^b:ℕ)=0 at e'
  rw [w,e,add_zero] at atPivot
  rw [w',e',zero_add,zero_add] at atRef
  change cone (2^i) (age i) 0+cone (2^b) (age i) 0=_
  have solve (a b c x y : F) (h : a+c=1+x) (h' : b+c=y) : x+y=1+(a+b) := by
    linear_combination -h-h' + twice c - twice (1:F)
  exact solve _ _ _ _ _ atPivot atRef

private theorem certified_center (t : ℕ) (ht : t<Rule30Window.windowN) :
    C t=bit (Rule30Window.centerBits.testBit t) := congrArg bit (Rule30Window.center_eq_bit t ht)

theorem actual_even_controls : shell 8 8 1=0 ∧ shell 10 10 1=1 := by
  have a : C (age 8+2^8)=0 := (certified_center _ (by decide)).trans (by decide +kernel)
  have b : C (age 8+2^10)=1 := (certified_center _ (by decide)).trans (by decide +kernel)
  have c : C (age 10+2^10)=C (age 10+2^12) :=
    (certified_center _ (by decide)).trans ((by decide +kernel : bit (Rule30Window.centerBits.testBit (age 10+2^10))=
       bit (Rule30Window.centerBits.testBit (age 10+2^12))).trans (certified_center _ (by decide)).symm)
  have convert (i : ℕ) (hi : 8 ≤ i) : shell i i 1=diag i (i+2) := (late_cone_identity i i 1 hi le_rfl).symm
  rw [convert 8 le_rfl,convert 10 (by decide),diag_read 8 10 le_rfl (by decide),diag_read 10 12 (by decide) (by decide),a,b,c,twice,zero_add,twice,add_zero]
  exact ⟨rfl,rfl⟩

/-- Omitting the even-gap hypothesis fails in actual Rule 30 at the original pivot. -/
theorem actual_odd_gap_failure : diag 8 9=1 ∧ cone 256 530 0=0 := by
  have c : C 530=0 := (certified_center _ (by decide)).trans (by decide +kernel)
  have c' : C 786=0 := (certified_center _ (by decide)).trans (by decide +kernel)
  have bits (k : ℕ) : U 530 ((k:ℤ)-530)=bit ((Rule30Window.row 530 530).testBit k) :=
    congrArg bit (Rule30Window.row_testBit 530 530 le_rfl k).symm
  have equal : U 530 (-256)=U 530 256 := (bits 274).trans ((by decide +kernel :
    bit ((Rule30Window.row 530 530).testBit 274)=bit ((Rule30Window.row 530 530).testBit 786)).trans (bits 786).symm)
  constructor
  · rw [diag_read 8 9 le_rfl (by decide)]
    change 1+(C 530+C 786)=1; rw [c,c',zero_add,add_zero]
  · have h := dyadic_flux 8 530
    change C 786+C 530=U 530 (-256)+U 530 256+cone 256 530 0 at h
    simp only [c,c',equal,twice,zero_add] at h
    exact h.symm

end Rule30Submission.SourceGraph
