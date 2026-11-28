import Rule30PrizeKit
import Rule30Equivalents.LinearRelations
import Rule30Equivalents.PowerSeriesF2
import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
import Ruliology.CellularAutomata.Rule30Window
import Ruliology.CellularAutomata.Rule30Realization

namespace Rule30Submission.GlobalRank
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30Equivalents LinearRelations
open scoped BigOperators
abbrev F := ZMod 2
abbrev Seq := ℕ → F
abbrev Row := ℤ → F
def bit (b : Bool) : F := if b then 1 else 0
def U (t : ℕ) (x : ℤ) := bit (cell t x)
def C (t : ℕ) := U t 0
def block (s : Seq) (a n m : ℕ) : Matrix (Fin n) (Fin m) F :=
  Matrix.of fun i j => s (a+i.val+j.val)

theorem finite_rank_iff_rational (b : ℕ → Bool) :
    (∃ r, ∀ n, (hankel F b n).rank ≤ r) ↔
    ∃ P Q : Polynomial F, Q.coeff 0 ≠ 0 ∧
      (Q : PowerSeries F) * PowerSeriesF2.series b = (P : PowerSeries F) :=
  (eventuallyPeriodic_iff_hankel_rank_bounded (K:=F) b).symm.trans
    (PowerSeriesF2.eventuallyPeriodic_iff_rational_coeff_zero b)

private theorem twice (x : F) : x+x=0 := by exact CharTwo.add_self_eq_zero _
private theorem bit_flip (b : Bool) : bit (!b)=bit b+1 := by cases b <;> decide

-- Linear propagation plus the adjacent-black term in Rule 30's algebraic normal form.
def linearAt (d : ℕ) (u : Row) (x : ℤ) := u (x-d)+u x+u (x+d)
def bond (t : ℕ) (x : ℤ) := U t x * U t (x+1)
def cone : ℕ → ℕ → Row
  | 0, _ => fun _ => 0
  | n+1, t => fun x => linearAt 1 (cone n t) x + bond (t+n) x

private theorem update (t : ℕ) (x : ℤ) : U (t+1) x = linearAt 1 (U t) x + bond t x := by
  change bit (rule (cell t (x-1)) (cell t x) (cell t (x+1))) = _
  unfold linearAt bond U
  cases cell t (x-1) <;> cases cell t x <;> cases cell t (x+1) <;> decide

private theorem linear_add (d : ℕ) (f g : Row) (x : ℤ) :
    linearAt d (fun i => f i+g i) x=linearAt d f x+linearAt d g x := by unfold linearAt; ring
private theorem linear_double (d : ℕ) (f : Row) (x : ℤ) :
    linearAt d (linearAt d f) x=linearAt (d+d) f x := by
  simp only [linearAt,Nat.cast_add,sub_sub,sub_add_cancel,add_sub_cancel_right,add_assoc]
  abel_nf
  simp [two_smul,twice]
  have h3 : (3:F)=1 := by decide
  rw [h3,one_mul]

def lin : ℕ → Row → Row
  | 0, u => u
  | n+1, u => linearAt 1 (lin n u)

private theorem lin_add (n m : ℕ) (u : Row) : lin (n+m) u=lin m (lin n u) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (linearAt 1) ih

theorem linear_dyadic (m : ℕ) (u : Row) : lin (2^m) u=linearAt (2^m) u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Nat.mul_two,lin_add,ih,ih]
    funext x; exact linear_double _ _ _

theorem duhamel (n t : ℕ) : U (t+n) = fun x => lin n (U t) x + cone n t x := by
  induction n with
  | zero => funext x; simp [lin,cone]
  | succ n ih =>
    funext x
    rw [show t+(n+1)=t+n+1 by omega,update,ih,linear_add]
    simp [lin,cone,add_assoc]

def flux (q t : ℕ) := U t (-(q:ℤ)) + U t q + cone q t 0

theorem dyadic_flux (m t : ℕ) : C (t+2^m)+C t=flux (2^m) t := by
  unfold C
  rw [congrFun (duhamel (2^m) t) 0,linear_dyadic]
  simp only [linearAt,zero_sub,zero_add,flux]
  have z := twice (U t 0)
  linear_combination z

def delta (s : Seq) (t : ℕ) := s t + s (t+1)
def jet : ℕ → Seq → Seq
  | 0, s => s
  | n+1, s => delta (jet n s)

private theorem jet_add_index (i j : ℕ) (s : Seq) : jet (i+j) s=jet j (jet i s) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg delta ih

theorem jet_dyadic (m : ℕ) (s : Seq) (t : ℕ) : jet (2^m) s t=s t+s (t+2^m) := by
  induction m generalizing s t with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ,Nat.mul_two,jet_add_index,ih,ih,ih,Nat.add_assoc]
    have z := twice (s (t+2^m))
    linear_combination z

-- Each finite difference of order < n is a linear form on an n-bit window.
private theorem jet_form {n k : ℕ} (hk : k<n) :
    ∃ v : Fin n → F, ∀ (s : Seq) t, jet k s t=∑ j, v j*s (t+j.val) := by
  let Q : Polynomial F := (Polynomial.X+1)^k
  let S := shiftₗ F
  have act (d : ℕ) (s : Seq) : Polynomial.aeval S ((Polynomial.X+1 : Polynomial F)^d) s = jet d s := by
    induction d with
    | zero => simp [jet]
    | succ d ih =>
      rw [pow_succ',map_mul,Module.End.mul_apply,ih,map_add,Polynomial.aeval_X,map_one]
      funext t
      change jet d s (t+1)+jet d s t=jet d s t+jet d s (t+1)
      exact add_comm _ _
  refine ⟨fun j => Q.coeff j,fun s t => ?_⟩
  rw [← act k]
  change Polynomial.aeval (shiftₗ F) Q s t=_
  rw [aeval_shiftₗ_apply_of_coeff (N:=n)]
  · exact (Fin.sum_univ_eq_sum_range (fun j => Q.coeff j * s (t+j)) n).symm
  intro j hj
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have deg : Q.natDegree≤k := by
    dsimp [Q]; rw [Polynomial.natDegree_pow]; simp
  omega

private theorem zero_jet {s : Seq} (n : ℕ) (a : ℕ) (h : ∀ k≤n, s (a+k)=0) : jet n s a=0 := by
  induction n generalizing a with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    change jet n s a + jet n s (a+1)=0
    rw [ih a (fun k hk => h k (by omega)),ih (a+1) (fun k hk => by
      simpa only [show a+1+k=a+(k+1) by omega] using h (k+1) (by omega)),add_zero]

private theorem jet_triangle {s : Seq} {a q : ℕ} (h : ∀ k≤q, jet q s (a+k)=1)
    (k : ℕ) (hk : k≤q) : jet (q+k) s a = if k=0 then 1 else 0 := by
  cases k with
  | zero => exact h 0 (by omega)
  | succ k =>
    have z : ∀ j≤k, delta (jet q s) (a+j)=0 := by
      intro j hj
      change jet q s (a+j)+jet q s (a+(j+1))=0
      rw [h j (by omega),h (j+1) (by omega),twice]
    rw [show q+(k+1)=(q+1)+k by omega,jet_add_index]
    exact zero_jet k a z

/-- A local flat layer of q-th differences produces an actual full-rank Hankel block. -/
theorem rank_from_jet {s : Seq} {q a : ℕ} (h : ∀ k≤q, jet q s (a+k)=1) :
    (block s a (q+1) (q+1)).rank=q+1 := by
  classical
  choose v form using fun i : Fin (q+1) => jet_form (k:=i.val) i.isLt
  let V : Matrix (Fin (q+1)) (Fin (q+1)) F := Matrix.of v
  let W : Matrix (Fin (q+1)) (Fin (q+1)) F := Matrix.of fun i => v i.rev
  let H := block s a (q+1) (q+1)
  let M := V * H * W.transpose
  have entry (i j : Fin (q+1)) : M i j = jet (i.val+j.rev.val) s a := by
    have left (l : Fin (q+1)) : (V*H) i l = jet i.val s (a+l.val) := by
      rw [form]; unfold V H block
      simp only [Matrix.mul_apply,Matrix.of_apply]
      congr 1; funext z; rw [show a+z.val+l.val=a+l.val+z.val by omega]
    simp only [M,Matrix.mul_apply,Matrix.transpose_apply,W,Matrix.of_apply,left]
    rw [jet_add_index,form]
    exact Finset.sum_congr rfl fun z _ => mul_comm _ _
  have dg (i : Fin (q+1)) : M i i=1 := by
    rw [entry,Fin.val_rev,show i.val+(q+1-(i.val+1))=q+0 by omega,jet_triangle h 0 (by omega),ite_eq_left rfl]
  have tri : M.IsUpperTriangular := by
    intro i j hij
    rw [entry,Fin.val_rev]
    have ij : j.val < i.val := hij
    rw [show i.val+(q+1-(j.val+1))=q+(i.val-j.val) by omega,jet_triangle h _ (by omega),ite_eq_right (by omega)]
  have det : M.det=1 := by rw [Matrix.det_of_isUpperTriangular tri]; simp [dg]
  have full : M.rank=q+1 := by
    have unit := (Matrix.isUnit_iff_isUnit_det M).mpr (det ▸ isUnit_one)
    simpa using Matrix.rank_of_isUnit M unit
  have low := (Matrix.rank_mul_le_left (V*H) W.transpose).trans (Matrix.rank_mul_le_right V H)
  exact le_antisymm (Matrix.rank_le_width _) (full.ge.trans low)

private theorem linear_symm (n : ℕ) (u : Row) (sym : ∀ x, u (-x)=u x) :
    ∀ x, lin n u (-x)=lin n u x := by
  induction n with
  | zero => exact sym
  | succ n ih =>
    intro x
    simp only [lin,linearAt]
    rw [show -x-(1:ℕ)= -(x+1) by omega,show -x+(1:ℕ)= -(x-1) by omega,ih,ih,ih]
    ring

/-- A scalar computed entirely from the nonlinear adjacent-black sources.
The two old cones compare mirror sites. The third cone begins at the current row. -/
def bondFlux (q t : ℕ) := cone t 0 (-(q:ℤ)) + cone t 0 q + cone q t 0

theorem pure_bond_flux (m t : ℕ) : C (t+2^m)+C t=bondFlux (2^m) t := by
  rw [dyadic_flux]
  let q := 2^m
  change U t (-(q:ℤ)) + U t q + _ = _
  have init (x : ℤ) : U 0 (-x)=U 0 x := by simp [U,cell]
  have prop := duhamel t 0
  rw [Nat.zero_add] at prop
  rw [congrFun prop (-(q:ℤ)),congrFun prop q,linear_symm t _ init]
  change (_+_) + (_+_) + _ = cone t 0 (-(q:ℤ))+cone t 0 q+cone q t 0
  linear_combination twice (lin t (U 0) (q:ℤ))

def rep (p : ℕ) (s : Seq) (t : ℕ) := ∑ j : Fin p, s (t+j.val)

private theorem rep_slide (p : ℕ) (s : Seq) (t : ℕ) :
    rep p s (t+1)+rep p s t=s (t+p)+s t := by
  induction p with
  | zero => simp [rep,twice]
  | succ p ih =>
    simp only [rep,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] at ih ⊢
    rw [show t+1+p=t+(p+1) by omega]
    linear_combination ih + twice (s (t+p))

def tap {p : ℕ} (v : Fin p → F) (s : Seq) (t : ℕ) := ∑ j, v j*s (t+j.val)

/-- Passing to a temporal linear filter does not increase the rank available
from the underlying finite rectangle. -/
theorem tap_rank_le (s : Seq) (a n p : ℕ) (v : Fin p → F) :
    (block (tap v s) a n n).rank ≤ (block s a n (n+p)).rank := by
  classical
  let H := block s a n (n+p)
  let selector (j : Fin n) (k : Fin p) : Fin (n+p) := ⟨j.val+k.val, by omega⟩
  let B : Matrix (Fin (n+p)) (Fin n) F := Matrix.of fun z j =>
    ∑ k : Fin p, if z=selector j k then v k else 0
  have eq : H*B=block (tap v s) a n n := by
    ext i j
    simp only [Matrix.mul_apply,B,Matrix.of_apply,Finset.mul_sum, mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp [H,block,tap,selector,Nat.add_assoc,mul_comm]
  rw [← eq]
  exact Matrix.rank_mul_le_left _ _

theorem rep_rank_le (s : Seq) (a n p : ℕ) :
    (block (rep p s) a n n).rank ≤ (block s a n (n+p)).rank := by
  have eq : tap (fun _ : Fin p => (1:F)) s = rep p s := by funext t; simp [rep,tap]
  rw [←eq]; exact tap_rank_le ..

/-- Repetition of a q-tick bond-flux word, with odd intervening parity, yields
an order q+1 rank witness on the original, unfiltered center. -/
theorem odd_return_rank (m a p : ℕ)
    (odd : rep p (bondFlux (2^m)) a=1)
    (ret : ∀ j<2^m, bondFlux (2^m) (a+j+p)=bondFlux (2^m) (a+j)) :
    2^m+1 ≤ (block C a (2^m+1) (2^m+1+p)).rank := by
  let q := 2^m
  have ones (j : ℕ) (hj : j≤q) : rep p (bondFlux q) (a+j)=1 := by
    induction j with
    | zero => exact odd
    | succ j ih =>
      have slide := rep_slide p (bondFlux q) (a+j)
      rw [ret j (by omega),twice,ih (by omega)] at slide
      change rep p (bondFlux q) (a+j+1)=1
      linear_combination slide - twice (1:F)
  have jets (j : ℕ) (hj : j≤q) : jet q (rep p C) (a+j)=1 := by
    rw [show q=2^m from rfl,jet_dyadic,←ones j hj]
    unfold rep
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show a+j+2^m+i.val=a+j+i.val+2^m by omega,add_comm,pure_bond_flux]
  exact (rank_from_jet jets).ge.trans (rep_rank_le _ _ _ _)

private theorem raw_block_le (a n m : ℕ) :
    (block C a n m).rank ≤ (hankel F center (a+n+m)).rank := by
  let i : Fin n → Fin (a+n+m) := fun z => ⟨a+z.val,by omega⟩
  let j : Fin m → Fin (a+n+m) := fun z => ⟨z.val,by omega⟩
  exact Matrix.rank_submatrix_le (hankel F center (a+n+m)) i j

theorem problem1_of_odd_returns
    (h : ∀ B, ∃ m a p : ℕ, B≤2^m ∧ rep p (bondFlux (2^m)) a=1 ∧
      ∀ j<2^m, bondFlux (2^m) (a+j+p)=bondFlux (2^m) (a+j)) :
    Rule30Prize.Problem1 := by
  apply (problem1_iff_hankel_rank_unbounded F).mpr
  intro r
  obtain ⟨m,a,p,hr,odd,ret⟩ := h r
  exact ⟨_,(hr.trans (Nat.le_succ _)).trans ((odd_return_rank m a p odd ret).trans (raw_block_le ..))⟩

/-- At a genuinely antiperiodic moving diagonal *every* sufficiently late
block of this order is nonsingular, independently of phase. -/
theorem actual_edge_blocks (m : ℕ) :
    ∃ j T, ∀ a≥T, (block (fun t => bit (Rule30Diagonals.D j t)) a (2^m+1) (2^m+1)).rank=2^m+1 := by
  obtain ⟨j,_,⟨T,h⟩,_⟩ := Rule30LeftAntiPeriod.D_antiperiodic_unbounded (2^m) (by positivity)
  refine ⟨j,T,fun a ha => rank_from_jet (fun k _ => ?_)⟩
  rw [jet_dyadic]
  rw [h _ (by omega),bit_flip,←add_assoc,twice,zero_add]

open Rule30Realization
def V150 (t : ℕ) (x : ℤ) := bit (run g150 t x)
private theorem evolve150 (a n : ℕ) : V150 (a+n)=lin n (V150 a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show a+(n+1)=a+n+1 by omega,lin,←ih]
    funext x
    change bit (xor (run g150 (a+n) (x-1)) (xor (run g150 (a+n) x) (run g150 (a+n) (x+1)))) = _
    unfold linearAt V150
    cases run g150 (a+n) (x-1) <;> cases run g150 (a+n) x <;> cases run g150 (a+n) (x+1) <;> decide

/-- The same dyadic edge rank signature occurs in the linear part of Rule 30,
on a true singleton spacetime whose center is identically black. -/
theorem rule150_control (m : ℕ) :
    (∀ t, V150 t 0=1) ∧ ∀ a, (block (fun t => V150 t ((2^m:ℕ)- (t:ℤ))) a
      (2^m+1) (2^m+1)).rank=2^m+1 := by
  refine ⟨fun t => by simp [V150,center150,bit],fun a => rank_from_jet (fun k _ => ?_)⟩
  rw [jet_dyadic]
  let q := 2^m
  let t := a+k
  change V150 t ((q:ℤ)-t)+V150 (t+q) ((q:ℤ)-(t+q:ℕ))=1
  rw [evolve150 t q,linear_dyadic m]
  change _ + linearAt q (V150 t) _=_
  have pos : 0<q := by dsimp [q]; positivity
  simp only [linearAt,Nat.cast_add]
  rw [show (q:ℤ)-(t+q) = -(t:ℤ) by omega,
      show -(t:ℤ)+(q:ℤ)=q-t by omega]
  have outside : V150 t (-(t:ℤ)-q)=0 := by
    rw [V150,run_eq_false_of_lt g150 rfl t _ (by omega)]; rfl
  have edge : V150 t (-(t:ℤ))=1 := by rw [V150,run_left_edge g150 rfl rfl]; rfl
  rw [outside,edge]
  linear_combination twice (V150 t ((q:ℤ)-t))

def gap (q : ℕ) (s : Seq) (t : ℕ) := s (t+q)+s t
def windows (q : ℕ) (f : Seq) (t : ℕ) (i : Fin (q+1)) := f (t+i.val)
def Charge (q : ℕ) (f : Seq) : Prop :=
  (fun _ : Fin (q+1) => (1:F)) ∈ Submodule.span F (Set.range (windows q f))

theorem charge_finite {q : ℕ} {f : Seq} (h : Charge q f) :
    ∃ (n : ℕ) (v : Fin n → F), ∀ j≤q, tap v f j=1 := by
  classical
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  let n := c.support.sup id + 1
  have sub : c.support ⊆ Finset.range n := fun t ht => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f:=id) ht))
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp)] at hc
  refine ⟨n,fun i => c i,fun j hj => ?_⟩
  have eq := congrFun hc (⟨j,by omega⟩ : Fin (q+1))
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,windows] at eq
  unfold tap
  rw [show (∑ k : Fin n, c k.val*f (j+k.val)) = ∑ k ∈ Finset.range n, c k*f (j+k) from Fin.sum_univ_eq_sum_range (fun z : ℕ => c z*f (j+z)) n]
  simpa only [Nat.add_comm j] using eq

theorem charged_rank {s : Seq} (m : ℕ) (h : Charge (2^m) (gap (2^m) s)) :
    ∃ n, 2^m+1 ≤ (block s 0 (2^m+1) n).rank := by
  obtain ⟨n,v,ones⟩ := charge_finite h
  have jets (j : ℕ) (hj : j≤2^m) : jet (2^m) (tap v s) (0+j)=1 := by
    rw [Nat.zero_add,jet_dyadic,←ones j hj]
    simp only [tap,gap,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show j+2^m+i.val=j+i.val+2^m by omega,mul_add,add_comm]
  exact ⟨_,(rank_from_jet jets).ge.trans (tap_rank_le ..)⟩

open Polynomial
private noncomputable def evalShift (A : Polynomial F) := Polynomial.aeval (shiftₗ F) A

/-- When the all-ones column is missing, an odd-parity stencil annihilates
every translated flux window. -/
theorem odd_stencil_of_no_charge {q : ℕ} {f : Seq} (h : ¬ Charge q f) :
    ∃ B : Polynomial F, B.natDegree≤q ∧ B.eval 1≠0 ∧ evalShift B f=0 := by
  classical
  obtain ⟨l,sep,ker⟩ := Submodule.exists_le_ker_of_notMem h
  let w := fun i : Fin (q+1) => l (Pi.single i 1)
  have form (x : Fin (q+1) → F) : l x=∑ i, w i*x i := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [w,mul_comm]
  let B := ∑ i : Fin (q+1), Polynomial.monomial i.val (w i)
  have degree : B.natDegree≤q := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_monomial_le _).trans (by omega)
  refine ⟨B,degree,?_,?_⟩
  · have e := form (fun _ => 1)
    simpa [B,Polynomial.eval_finsetSum,Polynomial.eval_monomial, e] using sep
  · funext t
    have z : l (windows q f t)=0 := ker (Submodule.subset_span ⟨t,rfl⟩)
    rw [form] at z
    simpa [evalShift,B,Polynomial.aeval_monomial,LinearMap.coe_sum,Finset.sum_apply,
      Module.End.mul_apply,Module.algebraMap_end_apply,shiftₗ_pow_apply,windows] using z

private theorem rank_bound_of_annihilator {s : Seq} {A : Polynomial F} (non : A≠0)
    (kill : evalShift A s=0) (a n m : ℕ) : (block s a n m).rank≤A.natDegree := by
  classical
  let d := A.natDegree
  let col (t : ℕ) (i : Fin n) := s (a+i.val+t)
  let base := (Finset.range d).image col
  let V := Submodule.span F (base : Set (Fin n → F))
  have lead : A.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr non
  have lead1 : A.coeff d=1 := by
    have opts : ∀ x:F, x=0 ∨ x=1 := by decide
    exact (opts _).resolve_left lead
  have all (j : ℕ) : col j ∈ V := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j<d
      · exact Submodule.subset_span (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩)
      let t := j-d
      have idx : t+d=j := by dsimp [t]; omega
      have z : col j = ∑ k ∈ Finset.range d, -(A.coeff k) • col (t+k) := by
        funext i
        have val := congrFun kill (a+i.val+t)
        change Polynomial.aeval (shiftₗ F) A s (a+i.val+t)=0 at val
        rw [aeval_shiftₗ_apply] at val
        change ∑ k ∈ Finset.range (d+1), A.coeff k * s (a+i.val+t+k)=0 at val
        rw [Finset.sum_range_succ,lead1,one_mul, Nat.add_assoc (a+i.val) t d,idx] at val
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,neg_mul,Finset.sum_neg_distrib,col]
        simpa [Nat.add_assoc] using eq_neg_of_add_eq_zero_right val
      rw [z]
      exact V.sum_mem fun k hk => V.smul_mem _ (ih _ (by have := Finset.mem_range.mp hk; omega))
  rw [Matrix.rank_eq_finrank_span_cols]
  calc _ ≤ Module.finrank F V := Submodule.finrank_mono (Submodule.span_le.mpr (by
         rintro _ ⟨j,rfl⟩; exact all j.val))
       _ ≤ base.card := finrank_span_finset_le_card base
       _ ≤ d := Finset.card_image_le.trans (by simp)

/-- Sharp quantitative converse. Absence of charge at ONE lag bounds every
finite consecutive Hankel rectangle of the original sequence, including all transients. -/
theorem no_charge_lag_rank_le {q d : ℕ} {s : Seq} (hd : 0<d) (h : ¬ Charge q (gap d s))
    (a n m : ℕ) : (block s a n m).rank≤q+d := by
  obtain ⟨B,deg,odd,kill⟩ := odd_stencil_of_no_charge h
  let D : Polynomial F := X^d+1
  have action : evalShift D s=gap d s := by
    funext t; simp [evalShift,D,shiftₗ_pow_apply,gap]
  have Dne : D≠0 := by
    intro z
    have eq := congrArg (fun A : Polynomial F => A.coeff d) z
    simp [D,Polynomial.coeff_one, Nat.ne_of_gt hd] at eq
  have Bne : B≠0 := by intro hb; simp [hb] at odd
  have ann : evalShift (B*D) s=0 := by
    change Polynomial.aeval (shiftₗ F) (B*D) s=0
    rw [map_mul,Module.End.mul_apply]; exact (congrArg (evalShift B) action).trans kill
  have bound : D.natDegree ≤ d := by
    exact (Polynomial.natDegree_add_le ..).trans (by simp)
  exact (rank_bound_of_annihilator (mul_ne_zero Bne Dne) ann a n m).trans
    (by rw [Polynomial.natDegree_mul Bne Dne]; omega)

theorem no_charge_rank_le {q : ℕ} {s : Seq} (hq : 0<q) (h : ¬ Charge q (gap q s))
    (a n m : ℕ) : (block s a n m).rank≤2*q := by
  simpa [two_mul] using no_charge_lag_rank_le hq h a n m

/-- The higher dyadic cone sums telescope from the lower scale. -/
theorem flux_double (m t : ℕ) : bondFlux (2^(m+1)) t =
    bondFlux (2^m) t + bondFlux (2^m) (t+2^m) := by
  rw [←pure_bond_flux,←pure_bond_flux,←pure_bond_flux,pow_succ,Nat.mul_two,←Nat.add_assoc]
  linear_combination -twice (C (t+2^m))

theorem problem1_iff_charged_cones : Rule30Prize.Problem1 ↔
    ∀ m, Charge (2^m) (bondFlux (2^m)) := by
  have eq (m : ℕ) : gap (2^m) C = bondFlux (2^m) := funext (pure_bond_flux m)
  constructor
  · intro prize m
    by_contra h
    rw [←eq] at h
    obtain ⟨n,hn⟩ := (problem1_iff_hankel_rank_unbounded F).mp prize (2*2^m+1)
    have bound := no_charge_rank_le (by positivity : 0<2^m) h 0 n n
    change (block C 0 n n).rank≤_ at bound
    have ident : block C 0 n n = Matrix.of (fun i j : Fin n => cK F (i.val+j.val)) := by
      ext i j; change C (0+i.val+j.val)=C (i.val+j.val); rw [Nat.zero_add]
    rw [ident] at bound
    omega
  · intro all
    apply (problem1_iff_hankel_rank_unbounded F).mpr
    intro r
    obtain ⟨n,hn⟩ := charged_rank r ((eq r).symm ▸ all r)
    have hr : r≤2^r+1 := (Nat.lt_two_pow_self (n:=r)).le.trans (Nat.le_succ _)
    exact ⟨_,(hr.trans hn).trans (raw_block_le ..)⟩

/-- Arbitrarily indexed finite rectangles have the very same boundedness
criterion as the increasing family of leading squares. -/
theorem arbitrary_finite_iff_periodic (b : ℕ → Bool) :
    (∃ r, ∀ (n m : ℕ) (i : Fin n → ℕ) (j : Fin m → ℕ),
      (Matrix.of (fun x y => toK F b (i x+j y))).rank≤r) ↔ Rule30Equivalents.EventuallyPeriodic b := by
  rw [eventuallyPeriodic_iff_hankel_rank_bounded (K:=F)]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,fun n => h n n Fin.val Fin.val⟩
  · rintro ⟨r,h⟩
    refine ⟨r,fun n m i j => ?_⟩
    let N := Finset.univ.sup i + Finset.univ.sup j + 1
    let I (x : Fin n) : Fin N := ⟨i x,by have := Finset.le_sup (f:=i) (Finset.mem_univ x); dsimp [N]; omega⟩
    let J (y : Fin m) : Fin N := ⟨j y,by have := Finset.le_sup (f:=j) (Finset.mem_univ y); dsimp [N]; omega⟩
    exact (Matrix.rank_submatrix_le (hankel F b N) I J).trans (h N)

private theorem first_pulse_rank {s : Seq} (N : ℕ) (off : ∀ j<N, s j=0) (on : s N=1) :
    (block s 0 (N+1) (N+1)).rank=N+1 := by
  let H := block s 0 (N+1) (N+1)
  let M := H.submatrix id Fin.rev
  have diag (i : Fin (N+1)) : M i i=1 := by
    change s (0+i.val+i.rev.val)=1
    rw [Fin.val_rev,show 0+i.val+(N+1-(i.val+1))=N by omega,on]
  have tri : M.IsLowerTriangular := by
    intro i j hj
    have lt : i.val<j.val := hj
    change s (0+i.val+j.rev.val)=0
    apply off; rw [Fin.val_rev]; omega
  have det : M.det=1 := by rw [Matrix.det_of_isLowerTriangular _ tri]; simp [diag]
  have full : M.rank=N+1 := by
    simpa using Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det _).mpr (det ▸ isUnit_one))
  exact le_antisymm (Matrix.rank_le_width _) (full.ge.trans (Matrix.rank_submatrix_le H id Fin.rev))

/-- An optimal counterexample to replacing 2q by a smaller universal bound. -/
def delayed (q t : ℕ) : F := if q≤t ∧ (t+1)%q=0 then 1 else 0

theorem no_charge_sharp (q : ℕ) (hq : 0<q) :
    ¬ Charge q (gap q (delayed q)) ∧ (block (delayed q) 0 (2*q) (2*q)).rank=2*q := by
  have per (t : ℕ) (ht : q≤t) : delayed q (t+q)=delayed q t := by
    simp [delayed,ht,show q≤t+q by omega,show t+q+1=t+1+q by omega]
  constructor
  · intro h
    obtain ⟨n,v,hv⟩ := charge_finite h
    have eq := hv q (Nat.le_refl _)
    have z (j : Fin n) : gap q (delayed q) (q+j.val)=0 := by
      rw [gap,per _ (by omega),twice]
    simp [tap,z] at eq
  · let N := 2*q-1
    have size : 2*q=N+1 := by dsimp [N]; omega
    rw [size]
    apply first_pulse_rank
    · intro j hj
      unfold delayed
      by_cases lo : q≤j
      · have lt : j+1-q<q := by dsimp [N] at hj; omega
        have e : (j+1)%q=j+1-q := by
          rw [show j+1=(j+1-q)+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt lt]
          omega
        simp [lo,e,show j+1-q≠0 by omega]
      · simp [lo]
    · have sz : N+1=2*q := size.symm
      simp [delayed,sz,show q≤N by dsimp [N]; omega]

/-- Stack h dyadic spacetime source sums, spacing their starting rows by q. -/
def tiled (q h : ℕ) (f : Seq) (t : ℕ) := ∑ i : Fin h, f (t+i.val*q)

theorem tiles_telescope (q h : ℕ) (s : Seq) (t : ℕ) :
    tiled q h (gap q s) t = gap (h*q) s t := by
  induction h with
  | zero => simp [tiled,gap,twice]
  | succ h ih =>
    change (∑ i : Fin (h+1), gap q s (t+i.val*q)) = _
    rw [Fin.sum_univ_castSucc]
    change tiled q h (gap q s) t + gap q s (t+h*q) = _
    rw [ih]; simp only [gap,Nat.succ_mul,←Nat.add_assoc]
    linear_combination twice (s (t+h*q))

theorem tiled_bonds (m h : ℕ) : tiled (2^m) h (bondFlux (2^m))=gap (h*2^m) C := by
  rw [←show gap (2^m) C=bondFlux (2^m) from funext (pure_bond_flux m)]
  funext t; exact tiles_telescope _ _ _ _

/-- Window span only decreases under a finite stack, regardless of offsets.
This makes positive evidence descend in scale and prevents independent new
information from being inferred solely by adding older cone identities. -/
theorem charge_of_tiled {r q h T : ℕ} {f : Seq}
    (yes : Charge r (fun t => tiled q h f (T+t))) : Charge r (fun t => f (T+t)) := by
  let V := Submodule.span F (Set.range (windows r (fun t => f (T+t))))
  have sub : Submodule.span F (Set.range (windows r (fun t => tiled q h f (T+t)))) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    have eq : windows r (fun t => tiled q h f (T+t)) t =
        ∑ k : Fin h, windows r (fun t => f (T+t)) (t+k.val*q) := by
      funext j
      simp only [windows,tiled,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [show T+(t+j.val)+k.val*q=T+(t+k.val*q+j.val) by omega]
    rw [eq]
    exact V.sum_mem fun k _ => Submodule.subset_span ⟨_,rfl⟩
  exact sub yes

/-- Any transient and any positive multiplier are allowed. A successful
stacked test already forces the same raw Hankel lower bound at its starting age. -/
theorem tiled_charge_rank (m h T : ℕ)
    (yes : Charge (2^m) (fun t => tiled (2^m) h (bondFlux (2^m)) (T+t))) :
    ∃ n, 2^m+1≤(block C T (2^m+1) n).rank := by
  have one := charge_of_tiled yes
  let s := fun t => C (T+t)
  have eq : (fun t => bondFlux (2^m) (T+t)) = gap (2^m) s := by
    funext t; simp [←pure_bond_flux,gap,s,Nat.add_assoc]
  rw [eq] at one
  obtain ⟨n,hn⟩ := charged_rank m one
  refine ⟨n,?_⟩
  have same : block s 0 (2^m+1) n=block C T (2^m+1) n := by ext; simp [block,s,Nat.add_assoc]
  rwa [same] at hn

theorem no_tiled_charge_rank (m h T : ℕ) (hh : 0<h)
    (no : ¬ Charge (2^m) (fun t => tiled (2^m) h (bondFlux (2^m)) (T+t))) (a n w : ℕ) :
    (block C (T+a) n w).rank ≤ 2^m+h*2^m := by
  let s := fun t => C (T+t)
  have eq : (fun t => tiled (2^m) h (bondFlux (2^m)) (T+t)) = gap (h*2^m) s := by
    funext t; simp [tiled_bonds,gap,s,Nat.add_assoc]
  rw [eq] at no
  have z := no_charge_lag_rank_le (by positivity : 0<h*2^m) no a n w
  have same : block s a n w=block C (T+a) n w := by ext; simp [block,s,Nat.add_assoc]
  rwa [same] at z

/-- A proposed period divides many tiled lags, including P times every dyadic
lag. These rectangles have exactly zero charge from the claimed transient onward. -/
theorem period_kills_tiled {T P : ℕ} (per : ∀ t≥T, C (t+P)=C t) (m h : ℕ)
    (mult : P ∣ h*2^m) (t : ℕ) (ht : T≤t) : tiled (2^m) h (bondFlux (2^m)) t=0 := by
  obtain ⟨k,hk⟩ := mult
  have repeatP (j : ℕ) : C (t+P*j)=C t := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega),ih]
  rw [tiled_bonds,gap,hk,repeatP,twice]

private theorem zero_uncharged (q : ℕ) : ¬Charge q (fun _ => 0) := by
  intro h
  obtain ⟨n,v,hv⟩ := charge_finite h
  simpa [tap] using hv 0 (by omega)

/-- The known Rule 30 edge witnesses themselves refute a rule that would
automatically lift one charged dyadic scale to its double. -/
theorem actual_edge_lift_fails (m : ℕ) : ∃ j T,
    let s := fun t => bit (Rule30Diagonals.D j (T+t))
    Charge (2^m) (gap (2^m) s) ∧ ¬ Charge (2^(m+1)) (gap (2^(m+1)) s) := by
  obtain ⟨j,_,⟨T,h⟩,_⟩ := Rule30LeftAntiPeriod.D_antiperiodic_unbounded (2^m) (by positivity)
  refine ⟨j,T,?_⟩
  let s := fun t => bit (Rule30Diagonals.D j (T+t))
  have flip (t : ℕ) : s (t+2^m)=s t+1 := by
    dsimp [s]; rw [←Nat.add_assoc,h _ (by omega),bit_flip]
  have one : gap (2^m) s=fun _ => 1 := by
    funext t; rw [gap,flip]; linear_combination twice (s t)
  have zero : gap (2^(m+1)) s=fun _ => 0 := by
    funext t; rw [gap,pow_succ,Nat.mul_two,←Nat.add_assoc,flip,flip]
    linear_combination twice (s t) + twice (1:F)
  change Charge _ (gap _ s) ∧ ¬Charge _ (gap _ s)
  rw [one,zero]
  exact ⟨Submodule.subset_span ⟨0,rfl⟩,zero_uncharged _⟩

/-- An odd-period control has a nonzero discrepancy at every dyadic lag
arbitrarily late and nevertheless has uniformly bounded Hankel rank. -/
def clock3 (t : ℕ) : Bool := decide (t%3=0)
theorem odd_period_control :
    (∀ n, (hankel F clock3 n).rank≤3) ∧ ∀ m T : ℕ, ∃ t≥T, clock3 (t+2^m)≠clock3 t := by
  constructor
  · exact fun n => hankel_rank_le (T:=0) (P:=3) (by decide)
      (fun t _ => by simp [clock3]) n
  · intro m T
    have hm : (2^m)%3=1 ∨ (2^m)%3=2 := by
      induction m with
      | zero => decide
      | succ m ih => rw [pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide
    refine ⟨3*T,by omega,?_⟩
    simp [clock3,Nat.add_mod,show (2^m)%3≠0 by omega]

/-- Pair collisions are literal equalities of shifts after cancelling the common bit. -/
theorem dyadic_injective_iff (b : ℕ → Bool) :
    Function.Injective (fun m : ℕ => gap (2^m) (toK F b)) ↔ ¬ Rule30Jen.EventuallyPeriodic b := by
  constructor
  · intro inj per
    have shifts := (ShiftOrbit.eventuallyPeriodic_iff_finite_shifts b).mp per
    have inf := Set.infinite_range_of_injective inj
    apply inf
    let f := fun (v : ℕ → Bool) (t : ℕ) => bit (v t)+toK F b t
    apply (shifts.image f).subset
    rintro _ ⟨m,rfl⟩
    refine ⟨fun t => b (2^m+t),⟨2^m,rfl⟩,?_⟩
    funext t; simp [f,bit,gap,toK,Nat.add_comm t]
  · intro no m n eq
    have shifts := (ShiftOrbit.eventuallyPeriodic_iff_not_injective_shifts b).not.mp no
    have inject := Classical.not_not.mp shifts
    have equal : (fun t => b (2^m+t))=(fun t => b (2^n+t)) := by
      funext t
      have val := congrFun eq t
      have bits := add_right_cancel (show toK F b (t+2^m)+toK F b t=toK F b (t+2^n)+toK F b t from val)
      simpa [Nat.add_comm t] using (toK_eq_toK_iff (K:=F)).mp bits
    have same := inject equal
    exact Nat.pow_right_injective (by decide : 1<2) same

theorem problem1_iff_infinitely_many_source_streams :
    Rule30Prize.Problem1 ↔ (Set.range (fun m : ℕ => bondFlux (2^m))).Infinite := by
  have eq : (fun m : ℕ => gap (2^m) (toK F center)) = (fun m => bondFlux (2^m)) :=
    funext (fun m => funext (pure_bond_flux m))
  rw [←eq]
  constructor
  · intro h
    exact Set.infinite_range_of_injective ((dyadic_injective_iff center).mpr h)
  · intro inf per
    have shifts := (ShiftOrbit.eventuallyPeriodic_iff_finite_shifts center).mp per
    apply inf
    let f := fun (v : ℕ → Bool) (t : ℕ) => bit (v t)+C t
    apply (shifts.image f).subset
    rintro _ ⟨m,rfl⟩
    refine ⟨fun t => center (2^m+t),⟨2^m,rfl⟩,?_⟩
    funext t; change bit (center (2^m+t))+C t=bit (center (t+2^m))+C t; rw [Nat.add_comm (2^m)]

theorem source_pair_odd_strip (m k t : ℕ) :
    bondFlux (2^(m+k)) t + bondFlux (2^m) t =
      tiled (2^m) (2^k-1) (bondFlux (2^m)) (t+2^m) := by
  rw [tiled_bonds,←pure_bond_flux,←pure_bond_flux,gap]
  have idx : t+2^m+(2^k-1)*2^m=t+2^(m+k) := by
    rw [Nat.sub_mul,pow_add,Nat.mul_comm (2^m) (2^k),Nat.one_mul]
    have : 2^m≤2^k*2^m := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  rw [idx]
  linear_combination twice (C t)

/-- A vanishing sliding h-block parity requires exact phase return. -/
private theorem tiled_slide (q h : ℕ) (f : Seq) (t : ℕ) :
    tiled q h f (t+q)+tiled q h f t=f (t+h*q)+f t := by
  induction h with
  | zero => simp [tiled,twice]
  | succ h ih =>
    simp only [tiled,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last] at ih ⊢
    rw [Nat.succ_mul,show t+q+h*q=t+(h*q+q) by omega]
    linear_combination ih + twice (f (t+h*q))

/-- On each residue class modulo q, a collision forces an odd periodic
source pattern with an even number of ones in a full block. The onset is explicit. -/
theorem collision_phase_law {m k T : ℕ}
    (hit : ∀ t≥T, bondFlux (2^(m+k)) t=bondFlux (2^m) t)
    (s : ℕ) (hs : T+2^m≤s) :
    let q := 2^m
    let h := 2^k-1
    tiled q h (bondFlux q) s=0 ∧ bondFlux q (s+h*q)=bondFlux q s := by
  let q := 2^m
  let h := 2^k-1
  have blocks (u : ℕ) (hu : T+q≤u) : tiled q h (bondFlux q) u=0 := by
    have law := source_pair_odd_strip m k (u-q)
    rw [hit _ (by omega),twice] at law
    simpa only [show u-q+2^m=u by change u-q+q=u; omega] using law.symm
  refine ⟨blocks s hs,?_⟩
  have slide := tiled_slide q h (bondFlux q) s
  change T+q≤s at hs
  rw [blocks s hs,blocks (s+q) (hs.trans (Nat.le_add_right _ _)),zero_add] at slide
  change bondFlux q (s+h*q)=bondFlux q s
  linear_combination -slide - twice (bondFlux q s)

theorem odd_clock_alternates_streams (m T : ℕ) :
    gap (2^(m+2)) (toK F clock3)=gap (2^m) (toK F clock3) ∧
    ∃ t≥T, gap (2^(m+1)) (toK F clock3) t≠gap (2^m) (toK F clock3) t := by
  have hm : (2^m)%3=1 ∨ (2^m)%3=2 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide
  constructor
  · funext t
    have same : (t+2^(m+2))%3=(t+2^m)%3 := by
      rw [pow_add]; change (t+2^m*4)%3=(t+2^m)%3; omega
    simp [gap,toK,clock3,same]
  · have diff : ∀ t, (t+2^m)%3=0 → (t+2^(m+1))%3≠0 := by
      intro t hit
      rw [pow_succ]
      omega
    let t := 3*(T+2^m)-2^m
    have z : (t+2^m)%3=0 := by dsimp [t]; omega
    refine ⟨t,by dsimp [t]; omega,?_⟩
    simp [gap,toK,clock3,z,diff t z]

private theorem late_separate {m n T : ℕ} (mn : m<n) (prize : Rule30Prize.Problem1) :
    ∃ t≥T, bondFlux (2^m) t≠bondFlux (2^n) t := by
  by_contra! no
  apply prize
  have lt : 2^m<2^n := Nat.pow_lt_pow_right (by decide) mn
  refine ShiftOrbit.eventuallyPeriodic_of_shift_eq (n:=T+2^m) (m:=T+2^n) (by omega) (fun t => ?_)
  have obs := no (T+t) (by omega)
  rw [←pure_bond_flux,←pure_bond_flux] at obs
  have same : toK F center (T+t+2^m)=toK F center (T+t+2^n) := add_right_cancel obs
  simpa only [show T+2^m+t=T+t+2^m by omega,show T+2^n+t=T+t+2^n by omega] using
    (toK_eq_toK_iff (K:=F)).mp same

/-- Future doubling preserves any equality of two whole discrepancy streams. -/
private theorem propagate_collision (s : Seq) (m d : ℕ)
    (eq : gap (2^(m+d)) s=gap (2^m) s) (j : ℕ) :
    gap (2^(m+j+d)) s=gap (2^(m+j)) s := by
  have shifts (k t : ℕ) : s (t+2^(m+k+d))=s (t+2^(m+k)) := by
    induction k generalizing t with
    | zero => exact add_right_cancel (congrFun eq t)
    | succ k ih =>
      let A := 2^(m+k)
      let B := 2^(m+k+d)
      rw [show m+(k+1)+d=(m+k+d)+1 by omega,show m+(k+1)=(m+k)+1 by omega,pow_succ,pow_succ]
      change s (t+B*2)=s (t+A*2)
      calc s (t+B*2) = s (t+B+A) := by rw [show t+B*2=t+B+B by omega]; exact ih (t+B)
           _ = s (t+A+A) := by rw [show t+B+A=t+A+B by omega]; exact ih (t+A)
           _ = _ := by rw [Nat.mul_two,Nat.add_assoc]
  funext t; exact congrArg (·+s t) (shifts j t)

/-- One pair per rung suffices, even when witnesses must occur arbitrarily
late. Each test is parity of an odd repunit of genuine nonlinear cones. -/
theorem problem1_iff_factorial_repunit_witnesses :
    Rule30Prize.Problem1 ↔ ∀ B T : ℕ, ∃ m≥B, ∃ t≥T,
      tiled (2^m) (2^(m.factorial)-1) (bondFlux (2^m)) (t+2^m)≠0 := by
  constructor
  · intro p B T
    have pos := Nat.factorial_pos B
    obtain ⟨t,ht,diff⟩ := late_separate (m:=B) (n:=B+B.factorial) (T:=T) (by omega) p
    refine ⟨B,le_rfl,t,ht,?_⟩
    rw [←source_pair_odd_strip]
    intro z
    apply diff
    linear_combination z - twice (bondFlux (2^(B+B.factorial)) t)
  · intro witnesses per
    have notInj : ¬Function.Injective (fun m : ℕ => gap (2^m) (toK F center)) :=
      fun inj => (dyadic_injective_iff center).mp inj per
    simp only [Function.Injective] at notInj
    push Not at notInj
    obtain ⟨x,y,eq,ne⟩ := notInj
    have pair : ∃ m d : ℕ, 0<d ∧ gap (2^(m+d)) C=gap (2^m) C := by
      rcases lt_or_gt_of_ne ne with xy|yx
      · exact ⟨x,y-x,by omega,by rw [show x+(y-x)=y by omega]; exact eq.symm⟩
      · refine ⟨y,x-y,by omega,?_⟩
        rw [show y+(x-y)=x by omega]; exact eq
    obtain ⟨m,d,hd,collision⟩ := pair
    obtain ⟨n,hn,t,_,odd⟩ := witnesses (max m d) 0
    have hm : m≤n := (Nat.le_max_left ..).trans hn
    have hn' : d≤n := (Nat.le_max_right ..).trans hn
    obtain ⟨l,hl⟩ := Nat.dvd_factorial hd hn'
    have step (j : ℕ) (hj : m≤j) : gap (2^(j+d)) C=gap (2^j) C := by
      simpa only [show m+(j-m)=j by omega] using propagate_collision C m d collision (j-m)
    have many (k : ℕ) : gap (2^(n+d*k)) C=gap (2^n) C := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,step _ (by omega),ih]
    have flip : bondFlux (2^(n+n.factorial)) t=bondFlux (2^n) t := by
      rw [←pure_bond_flux,←pure_bond_flux,hl]
      exact congrFun (many l) t
    apply odd
    rw [←source_pair_odd_strip,flip,twice]

open Rule30Diagonals

private def west19 (t : ℕ) := Rule30Window.row t t % 2^19
private def east19 (t : ℕ) := (Rule30Window.row t t >>> (2*t-18)) % 2^19

private theorem west19_bit (t j : ℕ) (h : j≤18) : (west19 t).testBit j=D j t := by
  simp only [west19,Nat.testBit_mod_two_pow,decide_eq_true (by omega : j<19),Bool.true_and,Rule30Window.row_testBit t t le_rfl,D]

private theorem east19_bit (t j : ℕ) (age : 18≤2*t) (h : j≤18) :
    (east19 t).testBit (18-j)=R j t := by
  simp only [east19,Nat.testBit_mod_two_pow,decide_eq_true (by omega : 18-j<19),
    Bool.true_and,Nat.testBit_shiftRight,Rule30Window.row_testBit t t le_rfl,R]
  congr 1; omega

-- The bounded computation initializes a deterministic strip recurrence.
-- Its 19 cells evolve autonomously on each side at every subsequent time.
private theorem west274 : west19 274=342547 := by decide +kernel
private theorem west530 : west19 530=342547 := by decide +kernel
private theorem east274 : east19 274=315254 := by decide +kernel
private theorem east530 : east19 530=315254 := by decide +kernel

private theorem strips_repeat (u : ℕ) : ∀ j≤18,
    D j (274+u)=D j (530+u) ∧ R j (274+u)=R j (530+u) := by
  induction u with
  | zero =>
    intro j hj
    constructor
    · rw [←west19_bit _ _ hj,←west19_bit _ _ hj,west274,west530]
    · rw [←east19_bit _ _ (by decide) hj,←east19_bit _ _ (by decide) hj,east274,east530]
  | succ u ih =>
    intro j hj
    cases j with
    | zero => simp [D_zero,R_zero]
    | succ j =>
      cases j with
      | zero =>
        change D 1 ((274+u)+1)=D 1 ((530+u)+1) ∧ R 1 ((274+u)+1)=R 1 ((530+u)+1)
        rw [D_one,D_one,R_one_succ,R_one_succ,(ih 1 (by omega)).2]
        exact ⟨rfl,rfl⟩
      | succ j =>
        change D (j+2) ((274+u)+1)=D (j+2) ((530+u)+1) ∧ R (j+2) ((274+u)+1)=R (j+2) ((530+u)+1)
        rw [D_step j (274+u),D_step j (530+u),R_step j (274+u),R_step j (530+u)]
        rw [(ih j (by omega)).1,(ih (j+1) (by omega)).1,(ih (j+2) hj).1,
            (ih j (by omega)).2,(ih (j+1) (by omega)).2,(ih (j+2) hj).2]
        exact ⟨rfl,rfl⟩

private theorem strips_phase (k : ℕ) :
    D 18 (274+256*k)=true ∧ R 18 (274+256*k)=false := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,←west19_bit 274 18 (by decide),
        ←east19_bit 274 18 (by decide) (by decide),west274,east274]
    decide
  | succ k ih =>
    have step := strips_repeat (256*k) 18 (by decide)
    rw [show 274+256*(k+1)=530+256*k by omega,←step.1,←step.2]
    exact ih

/-- At the true age q+18 the two spatial samples differ for EVERY dyadic
q at least 256. Every larger dyadic sample lies outside both fronts. -/
theorem actual_spatial_pivots (m : ℕ) (large : 8≤m) :
    let q := 2^m
    U (q+18) (-(q:ℤ))=1 ∧ U (q+18) q=0 ∧
      ∀ n>m, U (q+18) (-(2^n:ℕ):ℤ)=0 ∧ U (q+18) (2^n:ℕ)=0 := by
  let q := 2^m
  have fac : 2^m=256*2^(m-8) := by
    conv_lhs => rw [show m=8+(m-8) by omega,pow_add]
    norm_num
  have pos : 0<2^(m-8) := by positivity
  have id : q+18=274+256*(2^(m-8)-1) := by dsimp [q]; rw [fac]; omega
  have ⟨left,right⟩ := strips_phase (2^(m-8)-1)
  rw [←id] at left right
  change _ ∧ _ ∧ _
  have ld : D 18 (q+18)=cell (q+18) (-(q:ℤ)) := by unfold D; congr 1; omega
  have rd : R 18 (q+18)=cell (q+18) q := by unfold R; congr 1; omega
  rw [ld] at left; rw [rd] at right
  refine ⟨by change bit (cell (q+18) _)=1; rw [left]; rfl,
          by change bit (cell (q+18) _)=0; rw [right]; rfl,?_⟩
  intro n hn
  have big : q+18<2^n := by
    have step := Nat.pow_le_pow_right (by decide : 0<2) (by omega : m+1≤n)
    rw [pow_succ] at step
    dsimp [q]; omega
  constructor
  · change bit (cell (q+18) _)=0
    rw [cell_eq_false_of_lt _ _ (by omega)]; rfl
  · change bit (cell (q+18) _)=0
    rw [cell_eq_false_of_gt _ _ (by omega)]; rfl

def spatialSample (t q : ℕ) := U t (-(q:ℤ))+U t q

theorem spatial_witness_matrix (N : ℕ) :
    (Matrix.of (fun i j : Fin N => spatialSample (2^(8+i.val)+18) (2^(8+j.val)))).rank=N := by
  let M := Matrix.of (fun i j : Fin N => spatialSample (2^(8+i.val)+18) (2^(8+j.val)))
  have diag (i : Fin N) : M i i=1 := by
    obtain ⟨l,r,_⟩ := actual_spatial_pivots (8+i.val) (by omega)
    change spatialSample _ _ = 1
    unfold spatialSample; rw [l,r,add_zero]
  have tri : M.IsLowerTriangular := by
    intro i j ij
    have lt : i.val<j.val := ij
    have obs := (actual_spatial_pivots (8+i.val) (by omega)).2.2 (8+j.val) (by omega)
    change spatialSample _ _ = 0
    unfold spatialSample; rw [obs.1,obs.2,add_zero]
  have det : M.det=1 := by rw [Matrix.det_of_isLowerTriangular _ tri]; simp [diag]
  simpa [M] using Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det _).mpr (det ▸ isUnit_one))

/-- This comparison uses the whole actual row at q+18 and only future
adjacent-black sources. Equal future parities distinguish the TRUE streams. -/
theorem center_pair_at_spatial_pivot (m n : ℕ) (large : 8≤m) (mn : m<n) :
    let t := 2^m+18
    bondFlux (2^m) t≠bondFlux (2^n) t ↔ cone (2^m) t 0=cone (2^n) t 0 := by
  obtain ⟨l,r,big⟩ := actual_spatial_pivots m large
  obtain ⟨l',r'⟩ := big n mn
  dsimp only
  rw [←pure_bond_flux,←pure_bond_flux,dyadic_flux,dyadic_flux]
  simp only [flux,l,r,l',r',zero_add,add_zero]
  generalize cone (2^m) (2^m+18) 0=x
  generalize cone (2^n) (2^m+18) 0=y
  revert x y; decide

theorem problem1_of_surviving_spatial_pivots
    (h : ∀ B, ∃ m≥max 8 B, cone (2^m) (2^m+18) 0=cone (2^(m+m.factorial)) (2^m+18) 0) :
    Rule30Prize.Problem1 := by
  apply problem1_iff_factorial_repunit_witnesses.mpr
  intro B T
  obtain ⟨m,hm,par⟩ := h (max B T)
  have m8 : 8≤m := (Nat.le_max_left ..).trans hm
  have hBT : max B T≤m := (Nat.le_max_right ..).trans hm
  have diff := (center_pair_at_spatial_pivot m (m+m.factorial) m8
    (by have := Nat.factorial_pos m; omega)).mpr par
  refine ⟨m,(Nat.le_max_left ..).trans hBT,2^m+18,by have := Nat.lt_two_pow_self (n:=m); omega,?_⟩
  rw [←source_pair_odd_strip]
  intro z; apply diff
  linear_combination z - twice (bondFlux (2^(m+m.factorial)) (2^m+18))

private theorem lin_sum (t : ℕ) (f g : Row) :
    lin t (fun x => f x+g x)=fun x => lin t f x + lin t g x := by
  induction t with
  | zero => rfl
  | succ t ih => funext x; simp only [lin,ih,linear_add]

private theorem lin_translate (t : ℕ) (f : Row) (d : ℤ) :
    lin t (fun x => f (x+d))=fun x => lin t f (x+d) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x; simp only [lin,ih,linearAt]
    rw [show x-(1:ℕ)+d=x+d-1 by omega,show x+(1:ℕ)+d=x+d+1 by omega]
    rfl

private theorem first_two_bonds (x : ℤ) :
    bond 1 x = V150 0 x+V150 0 (x+1) ∧ bond 2 x=V150 0 (x+2) := by
  by_cases lo : x< -2
  · simp [bond,U,cell_eq_false_of_lt _ _ (by omega : x < -(1:ℕ)),
      cell_eq_false_of_lt _ _ (by omega : x < -(2:ℕ)),bit,V150,run,
      show x≠0 by omega,show x+1≠0 by omega,show x+2≠0 by omega]
  by_cases hi : 2<x
  · simp [bond,U,cell_eq_false_of_gt _ _ (by omega : (1:ℕ)<x),
      cell_eq_false_of_gt _ _ (by omega : (2:ℕ)<x),bit,V150,run,
      show x≠0 by omega,show x+1≠0 by omega,show x+2≠0 by omega]
  interval_cases x <;> decide

def firstResponse (t : ℕ) := lin t (bond 1) 0
def nextResponse (t : ℕ) := lin t (bond 2) 0
private theorem first_value (t : ℕ) : firstResponse t = 1+V150 t 1 := by
  have one : bond 1=fun x => V150 0 x+V150 0 (x+1) := funext (fun x => (first_two_bonds x).1)
  rw [firstResponse,one,lin_sum,lin_translate,←evolve150 0 t]
  simp [V150,center150,bit]
private theorem next_value (t : ℕ) : nextResponse t=V150 t 2 := by
  have two : bond 2=fun x => V150 0 (x+2) := funext (fun x => (first_two_bonds x).2)
  rw [nextResponse,two,lin_translate,←evolve150 0 t]
  simp

private theorem decimate150 (t : ℕ) : ∀ x : ℤ,
    V150 (2*t) (2*x)=V150 t x ∧ V150 (2*t) (2*x+1)=0 := by
  induction t with
  | zero =>
    intro x
    simp [V150,run,bit,show 2*x+1≠0 by omega]
  | succ t ih =>
    intro x
    have step : V150 (2*t+2)=linearAt 2 (V150 (2*t)) := by
      rw [evolve150]; exact linear_dyadic 1 _
    have one : V150 (t+1)=linearAt 1 (V150 t) := evolve150 t 1
    rw [Nat.mul_succ,step,one]
    simp only [linearAt]
    rw [show 2*x-(2:ℕ)=2*(x-1) by omega,show 2*x+(2:ℕ)=2*(x+1) by omega,
      show 2*x+1-(2:ℕ)=2*(x-1)+1 by omega,show 2*x+1+(2:ℕ)=2*(x+1)+1 by omega,
      (ih (x-1)).1,(ih x).1,(ih (x+1)).1,(ih (x-1)).2,(ih x).2,(ih (x+1)).2]
    simp

private theorem near_even (t : ℕ) : V150 (2*t) 1=0 := (decimate150 t 0).2
private theorem near_odd (t : ℕ) : V150 (2*t+1) 1=1+V150 t 1 := by
  rw [evolve150 (2*t) 1]
  change V150 (2*t) 0+V150 (2*t) 1+V150 (2*t) 2=_
  rw [near_even,(show V150 (2*t) 2=V150 t 1 from (decimate150 t 1).1)]
  simp [V150,center150,bit]

/-- At absolute age 2+(2k+1) the next real nonlinear source exactly cancels
the first, even though the first source alone has infinite discrepancy rank. -/
theorem next_layer_cancels (k : ℕ) : firstResponse (2*k+1)+nextResponse (2*k)=0 := by
  rw [first_value,next_value,near_odd,(show V150 (2*k) 2=V150 k 1 from (decimate150 k 1).1)]
  linear_combination twice (1:F) + twice (V150 k 1)

private def ticks : ℕ → ℕ → ℕ
  | 0,k => 2*k
  | m+1,k => 2*ticks m k+1
private def flag : ℕ → F
  | 0 => 0
  | m+1 => 1+flag m
private theorem ticks_value (m k : ℕ) : V150 (ticks m k) 1=flag m := by
  induction m with
  | zero => exact near_even k
  | succ m ih => rw [ticks,near_odd,ih]; rfl
private theorem ticks_index (m k : ℕ) : ticks m k+1=2^m*(2*k+1) := by
  induction m with
  | zero => simp [ticks]
  | succ m ih => rw [ticks,pow_succ,show 2^m*2*(2*k+1)=2*(2^m*(2*k+1)) by ring,←ih]; omega

/-- Time is relative to age two, when the first nonlinear source is deposited.
One arithmetic progression per scale distinguishes it from every larger scale. -/
theorem first_source_pivots (m k : ℕ) :
    ∃ t, t+1=2^m*(4*k+1) ∧ gap (2^m) firstResponse t=1 ∧
      ∀ n>m, gap (2^n) firstResponse t=0 := by
  let t := ticks m (2*k)
  have idx : t+1=2^m*(4*k+1) := by simpa only [show 2*(2*k)+1=4*k+1 by omega] using ticks_index m (2*k)
  refine ⟨t,idx,?_,?_⟩
  · have rel : t+2^m=ticks (m+1) k := by
      have e := ticks_index (m+1) k
      rw [pow_succ] at e
      have ar : 2^m*2*(2*k+1)=2^m*(4*k+1)+2^m := by ring
      omega
    rw [gap,rel,first_value,first_value,ticks_value,show V150 t 1=flag m from ticks_value ..,flag]
    linear_combination twice (1:F)+twice (flag m)
  · intro n mn
    let j := n-(m+1)
    have p : 2^n=2^m*2*2^j := by
      conv_lhs => rw [show n=(m+1)+j by dsimp [j]; omega,pow_add,pow_succ]
    have rel : t+2^n=ticks m (2*k+2^j) := by
      have e := ticks_index m (2*k+2^j)
      have ar : 2^m*(2*(2*k+2^j)+1)=2^m*(4*k+1)+2^m*2*2^j := by ring
      omega
    rw [gap,rel,first_value,first_value,ticks_value,show V150 t 1=flag m from ticks_value ..,twice]

private theorem center_prefix_bit (t : ℕ) (ht : t<Rule30Window.windowN) :
    C t=bit (Rule30Window.centerBits.testBit t) := congrArg bit (Rule30Window.center_eq_bit t ht)

/-- The true cone at the very same spatial pivot cancels one comparison and
preserves another. The observation time is 256+18 for both. -/
theorem mixed_pivot_control :
    bondFlux (2^8) 274=bondFlux (2^9) 274 ∧ bondFlux (2^8) 274≠bondFlux (2^10) 274 := by
  have dy (m : ℕ) : bondFlux (2^m) 274=C (274+2^m)+C 274 := (pure_bond_flux m 274).symm
  have lo : C (274+2^8)=0 := (center_prefix_bit _ (by decide)).trans (by decide +kernel)
  have mid : C (274+2^9)=0 := (center_prefix_bit _ (by decide)).trans (by decide +kernel)
  have hi : C (274+2^10)=1 := (center_prefix_bit _ (by decide)).trans (by decide +kernel)
  simp only [dy,lo,mid,hi]
  exact ⟨True.intro,fun h => zero_ne_one (add_right_cancel h)⟩

private theorem cone_split (a b t : ℕ) : cone (a+b) t =
    fun x => lin b (cone a t) x + cone b (t+a) x := by
  induction b with
  | zero => funext x; simp [lin,cone]
  | succ b ih =>
    funext x
    change linearAt 1 (cone (a+b) t) x + bond (t+(a+b)) x = _
    rw [ih,linear_add]
    simp only [lin,cone,add_assoc]

private theorem from_origin (t : ℕ) : C t=1+cone t 0 0 := by
  have eq := congrFun (duhamel t 0) 0
  rw [Nat.zero_add] at eq
  change C t=lin t (V150 0) 0+_ at eq
  rw [←evolve150 0 t] at eq
  simpa [V150,center150,bit] using eq

private theorem first_deposit : cone 2 0=bond 1 := by
  have blackZero : bond 0=fun _ => 0 := by
    funext x
    by_cases z : x=0
    · subst x; decide
    · simp [bond,U,cell,bit,z]
  funext x
  simp [cone,blackZero,linearAt]

theorem actual_early_decomposition (t : ℕ) :
    C (2+t)=1+firstResponse t+cone t 2 0 ∧
    C (3+t)=1+firstResponse (1+t)+nextResponse t+cone t 3 0 := by
  constructor
  · rw [from_origin,cone_split 2 t,first_deposit]
    simp [firstResponse,add_assoc]
  · have third : cone 3 0=fun x => lin 1 (bond 1) x+bond 2 x := by
      change (fun x => linearAt 1 (cone 2 0) x+bond 2 x)=_
      rw [first_deposit]; rfl
    rw [from_origin,cone_split 3 t,third,lin_sum]
    simp only [firstResponse,nextResponse,lin_add,Nat.zero_add,add_assoc]

/-- A freely chosen subsequence and one higher reference exponent. Subtract
the reference future cone at each true singleton pivot row. -/
def coneAtRows {N : ℕ} (age e : Fin N → ℕ) (b : ℕ) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j => cone (2^(e j)) (age i) 0+cone (2^b) (age i) 0

def readAtRows {N : ℕ} (age e : Fin N → ℕ) (b : ℕ) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j => bondFlux (2^(e j)) (age i)+bondFlux (2^b) (age i)

def coneMatrix {N : ℕ} (e : Fin N → ℕ) (b : ℕ) := coneAtRows (fun i => 2^(e i)+18) e b

def readMatrix {N : ℕ} (e : Fin N → ℕ) (b : ℕ) := readAtRows (fun i => 2^(e i)+18) e b

private theorem remove_future_contrasts (m b t : ℕ)
    (outside : spatialSample t (2^b)=0) :
    (bondFlux (2^m) t+bondFlux (2^b) t)+(cone (2^m) t 0+cone (2^b) t 0)=spatialSample t (2^m) := by
  have split (j : ℕ) : bondFlux (2^j) t=spatialSample t (2^j)+cone (2^j) t 0 :=
    (pure_bond_flux j t).symm.trans (dyadic_flux j t)
  have cancel (x a b : F) : (x+a+b)+(a+b)=x := by
    rw [add_assoc x a b,add_assoc,twice,add_zero]
  rw [split m,split b,outside,zero_add]
  exact cancel (spatialSample t (2^m)) (cone (2^m) t 0) (cone (2^b) t 0)

private theorem zeroProbe (t q : ℕ) (h : U t (-(q:ℤ))=0 ∧ U t q=0) : spatialSample t q=0 :=
  (congrArg₂ (· + ·) h.1 h.2).trans (zero_add 0)

private theorem contrast_matrix_identity {N : ℕ} (age e : Fin N → ℕ) (b : ℕ)
    (outside : ∀ i, spatialSample (age i) (2^b)=0) :
    readAtRows age e b + coneAtRows age e b = Matrix.of (fun i j => spatialSample (age i) (2^(e j))) :=
  Matrix.ext fun i j => remove_future_contrasts (e j) b (age i) (outside i)

private theorem pivot_identity {N : ℕ} (e : Fin N → ℕ) (b : ℕ)
    (large : ∀ i, 8≤e i) (above : ∀ i, e i<b) :
    readMatrix e b + coneMatrix e b = Matrix.of
      (fun i j => spatialSample (2^(e i)+18) (2^(e j))) :=
  contrast_matrix_identity (fun i => 2^(e i)+18) e b
    (fun i => zeroProbe (2^(e i)+18) (2^b) ((actual_spatial_pivots (e i) (large i)).2.2 b (above i)))

private theorem rank_sum_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) F) :
    (A+B).rank≤A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (show LinearMap.range (A.mulVecLin+B.mulVecLin) ≤
    LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin from by
      rintro _ ⟨x,rfl⟩
      exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- No individual survival assumption. Every dimension missed jointly by
the future cone columns forces a dimension of true discrepancy contrasts. -/
theorem simultaneous_rank_tradeoff {N : ℕ} (e : Fin N → ℕ) (b : ℕ) (inc : StrictMono e)
    (large : ∀ i, 8≤e i) (above : ∀ i, e i<b) :
    N ≤ (readMatrix e b).rank + (coneMatrix e b).rank := by
  let S := Matrix.of (fun i j => spatialSample (2^(e i)+18) (2^(e j)))
  have diag (i : Fin N) : S i i=1 := by
    obtain ⟨l,r,_⟩ := actual_spatial_pivots (e i) (large i)
    change spatialSample _ _=1; rw [spatialSample,l,r,add_zero]
  have tri : S.IsLowerTriangular := by
    intro i j hij
    have ij : i<j := hij
    have h := (actual_spatial_pivots (e i) (large i)).2.2 (e j) (inc ij)
    change spatialSample _ _=0; rw [spatialSample,h.1,h.2,add_zero]
  have det : S.det=1 := by rw [Matrix.det_of_isLowerTriangular _ tri]; simp [diag]
  have rank : S.rank=N := by
    simpa using Matrix.rank_of_isUnit S ((Matrix.isUnit_iff_isUnit_det _).mpr (det ▸ isUnit_one))
  have bound := rank_sum_le (readMatrix e b) (coneMatrix e b)
  rw [pivot_identity e b large above] at bound
  exact rank.ge.trans bound

private theorem common_class_at {N : ℕ} (age e : Fin N → ℕ) (b : ℕ)
    (same : ∀ i, bondFlux (2^(e i))=bondFlux (2^b)) : readAtRows age e b=0 := by
  apply Matrix.ext
  intro i j
  exact (congrArg (· + bondFlux (2^b) (age i)) (congrFun (same j) (age i))).trans (twice _)

/-- An entire class of equal streams forces full subsequent-cone rank on
every sampled finite subset, irrespective of spacing. -/
theorem simultaneous_erasure_cost {N : ℕ} (e : Fin N → ℕ) (b : ℕ) (inc : StrictMono e)
    (large : ∀ i, 8≤e i) (above : ∀ i, e i<b)
    (same : ∀ i, bondFlux (2^(e i))=bondFlux (2^b)) : (coneMatrix e b).rank=N := by
  have bound := simultaneous_rank_tradeoff e b inc large above
  have actual : readMatrix e b=0 := common_class_at (fun i => 2^(e i)+18) e b same
  rw [actual,Matrix.rank_zero,zero_add] at bound
  exact le_antisymm (Matrix.rank_le_width _) bound

/-- Only one deficient cone matrix is needed for each proposed exponent
period and onset. The selected scales may skip arbitrarily many failures. -/
theorem problem1_of_subsequence_cone_defects
    (defect : ∀ M d : ℕ, 0<d → ∃ (N : ℕ) (e : Fin N → ℕ) (b : ℕ), StrictMono e ∧
      (∀ i, 8≤e i ∧ e i<b ∧ M≤e i ∧ d ∣ b-e i) ∧ (coneMatrix e b).rank<N) :
    Rule30Prize.Problem1 := by
  intro per
  have noninj : ¬Function.Injective (fun m : ℕ => gap (2^m) C) := fun h =>
    (dyadic_injective_iff center).mp h per
  simp only [Function.Injective] at noninj
  push Not at noninj
  obtain ⟨x,y,h,ne⟩ := noninj
  have pair : ∃ M d, 0<d ∧ gap (2^(M+d)) C=gap (2^M) C := by
    rcases lt_or_gt_of_ne ne with xy|yx
    · exact ⟨x,y-x,by omega,by rw [show x+(y-x)=y by omega]; exact h.symm⟩
    · exact ⟨y,x-y,by omega,by rw [show y+(x-y)=x by omega]; exact h⟩
  obtain ⟨M,d,hd,coll⟩ := pair
  obtain ⟨N,e,b,inc,prop,low⟩ := defect M d hd
  have step (j : ℕ) (hj : M≤j) : gap (2^(j+d)) C=gap (2^j) C := by
    simpa only [show M+(j-M)=j by omega] using propagate_collision C M d coll (j-M)
  apply Nat.ne_of_lt low
  apply simultaneous_erasure_cost e b inc (fun i => (prop i).1) (fun i => (prop i).2.1)
  intro i
  obtain ⟨_,lt,hi,k,eq⟩ := prop i
  have pass (j : ℕ) : gap (2^(e i+d*j)) C=gap (2^(e i)) C := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,step _ (by omega),ih]
  funext t
  rw [←pure_bond_flux,←pure_bond_flux,show b=e i+d*k by omega]
  exact congrFun (pass k).symm t

/-- Three consecutive genuine singleton scales erase every pair comparison
at the smaller member's pivot. The fourth adjacent comparison also cancels. -/
theorem triple_erasure_control :
    let f := fun m t => bondFlux (2^m) t
    let u := fun m => 2^m+18
    f 10 (u 10)=f 11 (u 10) ∧ f 10 (u 10)=f 12 (u 10) ∧
    f 11 (u 11)=f 12 (u 11) ∧ f 12 (u 12)=f 13 (u 12) := by
  have test (m n t : ℕ) (ht : t+2^m<Rule30Window.windowN) (hn : t+2^n<Rule30Window.windowN)
      (bits : Rule30Window.centerBits.testBit (t+2^m)=Rule30Window.centerBits.testBit (t+2^n)) :
      bondFlux (2^m) t=bondFlux (2^n) t := by
    have equalBits : C (t+2^m)=C (t+2^n) :=
      (center_prefix_bit _ ht).trans ((congrArg bit bits).trans (center_prefix_bit _ hn).symm)
    exact (pure_bond_flux m t).symm.trans ((congrArg (· + C t) equalBits).trans (pure_bond_flux n t))
  dsimp only
  exact ⟨test 10 11 _ (by decide) (by decide) (by decide +kernel),
         test 10 12 _ (by decide) (by decide) (by decide +kernel),
         test 11 12 _ (by decide) (by decide) (by decide +kernel),
         test 12 13 _ (by decide) (by decide) (by decide +kernel)⟩

private theorem sample_rank_le_catalogue {N : ℕ} (age e : Fin N → ℕ) (b : ℕ) (catalogue : Finset Seq)
    (covers : ∀ i, bondFlux (2^(e i))=bondFlux (2^b) ∨ bondFlux (2^(e i)) ∈ catalogue) :
    (readAtRows age e b).rank≤catalogue.card := by
  classical
  let obs (s : Seq) (i : Fin N) := s (age i)+bondFlux (2^b) (age i)
  let cols := catalogue.image obs
  let V := Submodule.span F (cols : Set (Fin N → F))
  rw [Matrix.rank_eq_finrank_span_cols]
  calc _ ≤ Module.finrank F V := Submodule.finrank_mono (Submodule.span_le.mpr (by
         rintro _ ⟨j,rfl⟩
         change obs (bondFlux (2^(e j))) ∈ V
         rcases covers j with same|mem
         · rw [same,show obs (bondFlux (2^b))=0 from funext (fun i => twice _)]
           exact V.zero_mem
         · exact Submodule.subset_span (Finset.mem_image.mpr ⟨_,mem,rfl⟩)))
       _ ≤ cols.card := finrank_span_finset_le_card cols
       _ ≤ catalogue.card := Finset.card_image_le

/-- Each dimension of missing cone rank requires another distinct stream
besides the reference. No claim about which pair survives is needed. -/
theorem distinct_stream_cost {N : ℕ} (e : Fin N → ℕ) (b : ℕ) (inc : StrictMono e)
    (large : ∀ i, 8≤e i) (above : ∀ i, e i<b) (catalogue : Finset Seq)
    (covers : ∀ i, bondFlux (2^(e i))=bondFlux (2^b) ∨ bondFlux (2^(e i)) ∈ catalogue) :
    N ≤ (coneMatrix e b).rank + catalogue.card := by
  have upper : (readMatrix e b).rank≤catalogue.card :=
    sample_rank_le_catalogue (fun i => 2^(e i)+18) e b catalogue covers
  have trade := simultaneous_rank_tradeoff e b inc large above
  omega

/-- Unbounded deficits on ANY finite subselections, with no predetermined
spacing, suffice. Individual losses and long runs of erasures are allowed. -/
theorem problem1_of_unbounded_cone_deficits
    (holes : ∀ r : ℕ, ∃ (N : ℕ) (e : Fin N → ℕ) (b : ℕ), StrictMono e ∧
      (∀ i, 8≤e i ∧ e i<b) ∧ (coneMatrix e b).rank+r<N) : Rule30Prize.Problem1 := by
  classical
  apply problem1_iff_infinitely_many_source_streams.mpr
  intro finite
  obtain ⟨N,e,b,inc,prop,deficit⟩ := holes finite.toFinset.card
  have cost := distinct_stream_cost e b inc (fun i => (prop i).1) (fun i => (prop i).2)
    finite.toFinset (fun i => Or.inr (finite.mem_toFinset.mpr ⟨e i,rfl⟩))
  omega

end Rule30Submission.GlobalRank
