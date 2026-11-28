import R018

namespace Rule30Submission.Filter
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory Rule30Submission.Blocks

def readout (z : Field) (t : Nat) := run z t 0
def sample (q : Nat) (z : Field) : Field := fun x => z ((q:Int)*x)
def g := readout (point 1)

private theorem join (z : Field) (n t : Nat) : run z (n+t)=run (run z n) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg L ih

private theorem linear (z y : Field) (t : Nat) : run (add z y) t=add (run z t) (run y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    funext x
    simp [run,L,three,add,Bool.xor_comm,Bool.xor_left_comm]

private theorem frobenius (z : Field) (k : Nat) : run z (2^k)=skip (2^k) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,join,ih,ih]
    funext x
    generalize 2^k=q
    simp only [skip,three,show x-(q:Int)-q=x-((q+q:Nat):Int) by omega,
      show x+(q:Int)+q=x+((q+q:Nat):Int) by omega,sub_add_cancel,add_sub_cancel_right]
    simp [Bool.xor_left_comm,Bool.xor_comm]

theorem decimation (z : Field) (k t : Nat) :
    run (sample (2^k) z) t=sample (2^k) (run z (t*2^k)) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [Nat.succ_mul,join z (t*2^k) (2^k),frobenius,run,ih]
    funext x; simp [sample,skip,L,mul_sub,mul_add]

private theorem shell_add (z y : Field) (i : Nat) :
    shell (add z y) i=xor (shell z i) (shell y i) := by
  simp [shell,add,Bool.xor_comm,Bool.xor_left_comm]

private theorem shell_L (z : Field) (k : Nat) :
    shell (L z) (k+1)=three (shell z (k+2)) (shell z (k+1)) (shell z k) := by
  simp only [shell,L,three,show -((k+1:Nat):Int)-1= -((k+2:Nat):Int) by omega,
    show -((k+1:Nat):Int)+1= -(k:Int) by omega,
    show ((k+1:Nat):Int)-1=(k:Int) by omega,
    show ((k+1:Nat):Int)+1=((k+2:Nat):Int) by omega]
  simp [Bool.xor_comm,Bool.xor_left_comm]

private theorem advance (z : Field) (s : Nat) (h : Outer z s) (t : Nat) :
    Outer (run z t) (s+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    constructor
    · rw [show s+(t+1)=s+t+1 by omega,run,shell_L _ (s+t),ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]; rfl
    · intro j hj
      obtain ⟨m,rfl⟩ : ∃ m,j=m+1 := ⟨j-1,by omega⟩
      rw [run,shell_L,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]; rfl

private theorem lag_outer (z : Field) (s o P : Nat) (hp : 0<P) (h : Outer z s) :
    Outer (add (run z (o+P)) (run z o)) (s+(o+P)) := by
  have a := advance z s h (o+P)
  have b := advance z s h o
  constructor
  · rw [shell_add,a.1,b.2 _ (by omega)]; rfl
  · intro i hi; rw [shell_add,a.2 _ hi,b.2 _ (by omega)]; rfl

private theorem crop (z : Field) (q m : Nat) (hq : 0<q) (h : Outer z (m*q)) :
    Outer (sample q z) m := by
  have sc (j : Nat) : shell (sample q z) j=shell z (j*q) := by
    simp [shell,sample,Int.mul_comm]
  exact ⟨(sc m).trans h.1,fun j hj => (sc j).trans (h.2 _ (Nat.mul_lt_mul_of_pos_right hj hq))⟩

-- A symmetric remainder contributes only its initial center bit.
private theorem mirror_of_shell (z : Field) (h : ∀ i, shell z i=false) : mirror z := by
  have hz (i : Nat) : z (-(i:Int))=z i := by simpa [shell] using h i
  intro x
  cases x with
  | ofNat n => exact hz n
  | negSucc n =>
    convert (hz (n+1)).symm using 2 <;> omega

theorem one_shell (z : Field) (h : Outer z 1) (t : Nat) :
    readout z t=xor (z 0) (g t) := by
  have sym : mirror (add z (point 1)) := by
    apply mirror_of_shell
    intro i
    rw [shell_add]
    rcases i with _|i
    · simp [shell]
    · cases i with
      | zero => rw [h.1]; rfl
      | succ i =>
        rw [h.2 _ (by omega)]
        rfl
  have e := mirror_center _ sym t
  rw [linear] at e
  change xor (readout z t) (g t)=xor (z 0) false at e
  rw [Bool.xor_false] at e
  rw [← e]; simp

theorem signature_nonperiodic : ¬EventuallyPeriodic (lag 1 g) := by
  apply lag_nonperiodic _ 1 (by decide)
  apply asymmetric_trace (point 1) 1
  refine ⟨rfl,?_⟩
  intro j hj
  simp only [shell,point,Nat.cast_one,decide_eq_false (by omega : -(j:Int)≠ -(1:Int)),
    decide_eq_false (by omega : (j:Int)≠ -(1:Int))]; rfl

-- Translate a trace to its absolute birth age, with zero prehistory.
def startAt (B : Nat) (f : Nat → Bool) (t : Nat) := if B≤t then f (t-B) else false
def phase (q P : Nat) (f : Nat → Bool) (n : Nat) := lag P f ((n+1)*q+1-P)
def extract (q P : Nat) (f : Nat → Bool) := lag 1 (phase q P f)

-- Exact pullback of the sampled lag after an arbitrary number of coarse ticks.
private theorem pullback (k P B M : Nat) (z : Field) (_hp : P≤2^k)
    (arrived : B+P≤(M+1)*2^k+1) (t : Nat) :
    phase (2^k) P (startAt B (readout z)) (M+t)=
    readout (sample (2^k) (add (run z (((M+1)*2^k+1-P-B)+P))
      (run z ((M+1)*2^k+1-P-B)))) t := by
  let q := 2^k
  let o := (M+1)*q+1-P-B
  have eqn : (M+t+1)*q=(M+1)*q+t*q := by
    rw [show M+t+1=M+1+t by omega,Nat.add_mul]
  have enough : P≤(M+1)*q+1 := by dsimp [q]; omega
  change lag P (startAt B (readout z)) ((M+t+1)*q+1-P)=
    readout (sample q (add (run z (o+P)) (run z o))) t
  have h1 : B≤(M+1)*q+t*q+1-P := by dsimp [q] at *; omega
  have h2 : B≤(M+1)*q+t*q+1-P+P := by omega
  simp only [lag,startAt,eqn,h1,h2,ite_true]
  unfold readout
  rw [decimation]
  simp only [sample,Int.mul_zero,linear,add,← join]
  congr 2 <;> dsimp [o,q] at * <;> omega

-- The same filter sends every sufficiently early asymmetric edge at depth B-1
-- to a single canonical trace, including its sign (constant term is removed).
theorem early (k P s : Nat) (z : Field) (h : Outer z s) (hp : 0<P)
    (fits : s+P≤2^k) :
    extract (2^k) P (startAt (s+1) (readout z))=lag 1 g := by
  let o := (0+1)*2^k+1-P-(s+1)
  let v := add (run z (o+P)) (run z o)
  have top : Outer v (1*2^k) := by
    have e := lag_outer z s o P hp h
    rwa [show s+(o+P)=1*2^k by dsimp [o]; omega] at e
  have form (t : Nat) : phase (2^k) P (startAt (s+1) (readout z)) t=
      xor (sample (2^k) v 0) (g t) := by
    have eqn := pullback k P (s+1) 0 z (by omega) (by omega) t
    rw [Nat.zero_add] at eqn
    exact eqn.trans (one_shell _ (crop _ _ 1 (Nat.two_pow_pos _) top) t)
  funext t
  simp [extract,lag,form,Bool.xor_left_comm,Bool.xor_comm]

private theorem source_outer (a : Nat) : Outer (Q (a+1)) (a+1) := by
  have w : Q (a+1) (-((a+1:Nat):Int))=true := by
    simp only [Q,cell_left_edge,Bool.true_and]
    have d := D_one a
    unfold D at d
    convert d using 2; omega
  have e : Q (a+1) (a+1:Nat)=false := by
    rw [Q,cell_eq_false_of_gt (a+1) (((a+1:Nat):Int)+1) (by omega),Bool.and_false]
  refine ⟨by rw [shell,w,e]; rfl,?_⟩
  intro j hj
  simp only [shell,Q,cell_eq_false_of_lt (a+1) (-(j:Int)) (by omega),
    cell_eq_false_of_gt (a+1) (j:Int) (by omega),Bool.false_and,Bool.xor_self]

def emission (a : Nat) := startAt (a+1) (readout (Q a))

theorem early_emission (a k P : Nat) (hp : 0<P) (fits : a+1+P≤2^k) :
    extract (2^k) P (emission (a+1))=lag 1 g :=
  early k P (a+1) _ (source_outer a) hp fits

theorem all_ages (s k P : Nat) (z : Field) (edge : Outer z s) (hp : 0<P) (width : P≤2^k) :
    ¬EventuallyPeriodic (extract (2^k) P (startAt (s+1) (readout z))) := by
  apply lag_nonperiodic _ 1 (by decide)
  let M := s+P
  let q := 2^k
  have big : M+1≤(M+1)*q := by
    simpa using Nat.mul_le_mul_left (M+1) (Nat.two_pow_pos k)
  let o := (M+1)*q+1-P-(s+1)
  let v := add (run z (o+P)) (run z o)
  have top : Outer v ((M+1)*q) := by
    have e := lag_outer z s o P hp edge
    rwa [show s+(o+P)=(M+1)*q by dsimp [o]; dsimp [M] at big; dsimp [M]; omega] at e
  have form (t : Nat) : phase q P (startAt (s+1) (readout z)) (M+t)=readout (sample q v) t :=
    pullback k P (s+1) M _ width (by change s+1+P≤(M+1)*q+1; dsimp [M] at big ⊢; omega) t
  rintro ⟨T,b,hb,per⟩
  apply asymmetric_trace _ _ (crop v q (M+1) (Nat.two_pow_pos _) top)
  refine ⟨T,b,hb,fun t ht => ?_⟩
  change readout (sample q v) (t+b)=readout (sample q v) t
  rw [← form,← form,← Nat.add_assoc,per (M+t) (by omega)]

theorem every_emission (a k P : Nat) (hp : 0<P) (width : P≤2^k) :
    ¬EventuallyPeriodic (extract (2^k) P (emission (a+1))) :=
  all_ages _ _ _ _ (source_outer a) hp width

theorem odd_groups (a n k P : Nat) (takeRow : Nat → Bool)
    (odd : parity takeRow n=true) (hp : 0<P) (width : P≤2^k) :
    ¬EventuallyPeriodic (extract (2^k) P (startAt (a+n+1) (readout (block a takeRow n)))) := by
  apply all_ages _ _ _ _ _ hp width
  have b := block_boundary a takeRow n
  constructor
  · rw [shell,b.west,b.east,odd]; rfl
  · intro j hj
    rw [shell,b.outside _ (Or.inl (by omega)),b.outside _ (Or.inr (by omega))]; rfl

-- Choose a one-sided representative for each reflected pair in characteristic two.
def folded (z : Field) : Field := fun x => if x<0 then xor (z x) (z (-x)) else false

theorem reflection_readout (z : Field) (t : Nat) :
    readout z t=xor (z 0) (readout (folded z) t) := by
  have sym : mirror (add z (folded z)) := by
    intro x
    rcases lt_trichotomy x 0 with h|h|h
    · simp [add,folded,h,show ¬ 0<x by omega]
    · simp [h]
    · simp [add,folded,h,show ¬ x<0 by omega]
  have e := mirror_center _ sym t
  rw [linear] at e
  change xor (readout z t) (readout (folded z) t)=xor (z 0) (folded z 0) at e
  simp only [folded,lt_irrefl,ite_false,Bool.xor_false] at e
  exact (by decide : ∀ a b c : Bool,xor a b=c → a=xor c b) _ _ _ e

private theorem even_outer (b : Nat) : Outer (cell (2*b+2)) (2*b+1) := by
  let B := 2*b+2
  have w := D_one (2*b+1)
  have e := R_one_eq B
  rw [show B%2=0 by dsimp [B]; omega] at e
  constructor
  · unfold D at w; unfold R at e
    change shell (cell B) (2*b+1)=true
    rw [shell,show -((2*b+1:Nat):Int)=((1:Nat):Int)-((2*b+1+1:Nat):Int) by omega,
      show ((2*b+1:Nat):Int)=((B:Nat):Int)-((1:Nat):Int) by dsimp [B]; omega]
    change xor (cell (2*b+1+1) _) (cell B _)=true
    rw [w,e]; rfl
  · intro j hj
    by_cases atEdge : j=B
    · subst j
      have r := R_zero B
      simp only [R,Nat.cast_zero,sub_zero] at r
      change shell (cell B) B=false
      rw [shell,cell_left_edge,r]; rfl
    · rw [shell,cell_eq_false_of_lt _ _ (by dsimp [B] at atEdge; omega),
        cell_eq_false_of_gt _ _ (by dsimp [B] at atEdge; omega)]; rfl

def center (t : Nat) := cell t 0
def future (B : Nat) := startAt B (fun t => net B t 0)

private theorem center_split (B n : Nat) (h : B≤n) :
    center n=xor (startAt B (readout (cell B)) n) (future B n) := by
  have e := congrFun (duhamel B (n-B)) 0
  simpa only [center,startAt,future,h,ite_true,readout,add,show B+(n-B)=n by omega] using e

theorem actual_filter (b k P n : Nat) (hp : 0<P) (fits : 2*b+1+P≤2^k) :
    extract (2^k) P center n=xor (lag 1 g n) (extract (2^k) P (future (2*b+2)) n) := by
  let B := 2*b+2
  let q := 2^k
  let old := startAt B (readout (cell B))
  have earlyBit : extract q P old=lag 1 g := early k P (2*b+1) _ (even_outer b) hp fits
  rw [← earlyBit]
  have eqn (j : Nat) : phase q P center j=xor (phase q P old j) (phase q P (future B) j) := by
    let v := (j+1)*q+1-P
    have long : q≤(j+1)*q := by simpa using Nat.mul_le_mul_right q (show 1≤j+1 by omega)
    have large : B≤v := by dsimp [v,B]; change 2*b+1+P≤q at fits; omega
    change xor (center (v+P)) (center v)=_
    rw [center_split B (v+P) (by omega),center_split B v large]
    change xor (xor (old (v+P)) (future B (v+P))) (xor (old v) (future B v))=
      xor (xor (old (v+P)) (old v)) (xor (future B (v+P)) (future B v))
    simp [Bool.xor_comm,Bool.xor_left_comm]
  change xor (phase q P center (n+1)) (phase q P center n)=_
  rw [eqn,eqn]
  exact (by decide : ∀ a b c d : Bool, xor (xor a b) (xor c d)=xor (xor a c) (xor b d)) _ _ _ _

theorem actual_masking : extract 4 1 center 0=false ∧ lag 1 g 0=true ∧
    extract 4 1 (future 2) 0=true := by decide +kernel

theorem required_tail (b k P T n : Nat) (hp : 0<P) (fits : 2*b+1+P≤2^k)
    (per : ∀ t≥T,center (t+P)=center t) (late : T≤(n+1)*2^k+1-P) :
    extract (2^k) P (future (2*b+2)) n=lag 1 g n := by
  have quiet (j : Nat) (hj : T≤(j+1)*2^k+1-P) : phase (2^k) P center j=false := by
    simp only [phase,lag,per _ hj,Bool.xor_self]
  have next : T≤(n+1+1)*2^k+1-P := by rw [Nat.succ_mul]; omega
  have e := actual_filter b k P n hp fits
  change xor (phase (2^k) P center (n+1)) (phase (2^k) P center n)=_ at e
  rw [quiet _ next,quiet _ late] at e
  exact (by decide : ∀ a b : Bool,xor false false=xor a b → b=a) _ _ e

end Rule30Submission.Filter
