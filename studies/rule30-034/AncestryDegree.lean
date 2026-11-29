import R033
import Mathlib.Data.Finset.Interval

namespace Rule30Submission.AncestryDegree
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision
open Rule30Submission.CounterLift

/-- The word lists cells from east to west, starting at coordinate zero. -/
def target (w : List Bool) (x : Int) : Bool :=
  if 0 < x then false else w[(-x).toNat]?.getD false

def back (y : Bool) (p : Bool × Bool) := (xor y (p.1 || p.2), p.1)

def state (w : List Bool) : Nat → Bool × Bool
  | 0 => (false,false)
  | n+1 => back (w[n]?.getD false) (state w n)

def predRow (w : List Bool) (x : Int) := (state w (-x).toNat).1

private theorem pair (w : List Bool) (n : Nat) :
    (predRow w (-(n:Int)), predRow w (-(n:Int)+1)) = state w n := by
  cases n with
  | zero => rfl
  | succ n =>
    refine Prod.ext ?_ ?_
    · simp [predRow]
    · simp [predRow,state,back]

theorem decodes (w : List Bool) : evol (predRow w) 1=target w := by
  funext x
  by_cases pos : 0<x
  · have off (z : Int) (nonneg : 0≤z) : predRow w z=false := by
      simp [predRow,Int.toNat_of_nonpos (by omega : -z≤0),state]
    simp [target,pos,evol,off (x-1) (by omega),off x (by omega),off (x+1) (by omega),rule]
  · let n:=(-x).toNat
    have xx : x= -(n:Int) := by dsimp [n]; omega
    have a:=pair w n
    rw [←xx] at a
    have step : predRow w (x-1)=xor (w[n]?.getD false) (predRow w x || predRow w (x+1)) := by
      have hn : (-(x-1)).toNat=n+1 := by dsimp [n]; omega
      simp only [predRow,hn,state,back,←a]
    change rule (predRow w (x-1)) (predRow w x) (predRow w (x+1))=_
    simp [step,rule,target,pos,n]

def finiteImage (w : List Bool) : Prop := ∃ v : Row, Bounded v ∧ evol v 1=target w

private theorem correct (w : List Bool) : finiteImage w ↔ Bounded (predRow w) := by
  refine ⟨?_,fun b=>⟨_,b,decodes w⟩⟩
  rintro ⟨v,b,eqn⟩
  suffices v=predRow w by rwa [←this]
  by_contra diff
  have split : ∃x,v x≠predRow w x := by
    by_contra! same
    exact diff (funext same)
  obtain ⟨R,clear⟩:=b
  obtain ⟨q,_,split'⟩:=SeedInvariant.last_difference v (predRow w) R (fun x gt=>by
    rw [clear x (by omega : x < -(R:Int) ∨ (R:Int)<x)]
    simp [predRow,Int.toNat_of_nonpos (by omega : -x≤0),state]) split
  exact (split' 1).1 (by rw [eqn,decodes])

def scan (p : Bool × Bool) (w : List Bool) := w.foldl (fun p y=>back y p) p

private theorem on_word (w : List Bool) (n : Nat) (le : n≤w.length) :
    state w n=scan (false,false) (w.take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n<w.length := by omega
    rw [state,ih (by omega),List.take_add_one]
    simp only [scan,List.foldl_append,List.getElem?_eq_getElem lt]
    rfl

private theorem tail_step (w : List Bool) (n : Nat) (ge : w.length≤n) :
    state w (n+1)=back false (state w n) := by
  simp [state,List.getElem?_eq_none ge]

private theorem constant_tail (w : List Bool) {n : Nat} (ge : w.length≤n) (e : Bool)
    (base : state w n=(e,e)) (k : Nat) : state w (n+k)=(e,e) := by
  induction k with
  | zero => simpa using base
  | succ k ih => rw [Nat.add_succ,tail_step w _ (by omega),ih]; cases e <;> rfl

/-- The block marker is optional and always has two white sites on its western side. -/
def markers : List Bool → List Bool
  | [] => []
  | b::r => b::false::false::markers r

def guarded (bits : List Bool) := [true,true,true] ++ markers bits ++ [true,true,true]

private theorem latch (bits : List Bool) (e : Bool) :
    scan (e,e) (markers bits)=(e || bits.any id,e || bits.any id) := by
  induction bits generalizing e with
  | nil => simp [markers,scan]
  | cons b r ih =>
    change scan (back false (back false (back b (e,e)))) (markers r)=_
    cases e <;> cases b
    · simpa [back] using ih false
    · simpa [back] using ih true
    · simpa [back] using ih true
    · simpa [back] using ih true

private theorem exit_state (bits : List Bool) :
    state (guarded bits) (guarded bits).length =
      if bits.any id then (true,false) else (false,false) := by
  rw [on_word _ _ (le_refl _), List.take_length]
  have h:=latch bits false
  simp only [Bool.false_or] at h
  simp only [guarded,scan,List.foldl_append]
  change scan (scan (false,false) (markers bits)) [true,true,true]=_
  rw [h]
  cases bits.any id <;> rfl

/-- Both occupied endpoint guards are fixed. A finite antecedent exists
exactly at the zero assignment to all the freely placed interior markers. -/
theorem guarded_image (bits : List Bool) : finiteImage (guarded bits) ↔ bits.any id=false := by
  rw [correct]
  let w:=guarded bits
  let n:=w.length
  have exit:=exit_state bits
  change state w n=_ at exit
  cases hb : bits.any id with
  | false =>
    have end0 : state w n=(false,false) := by simpa [hb] using exit
    refine ⟨fun _=>rfl,fun _=>⟨n,fun x out=>?_⟩⟩
    change (state w (-x).toNat).1=false
    rcases out with lo|hi
    · have le : n≤(-x).toNat := by omega
      have atx:=constant_tail w (n:=n) (le_refl _) false end0 ((-x).toNat-n)
      rw [show n+((-x).toNat-n)=(-x).toNat by omega] at atx
      rw [atx]
    · simp [Int.toNat_of_nonpos (by omega : -x≤0),state]
  | true =>
    have end1 : state w n=(true,false) := by simpa [hb] using exit
    have next : state w (n+1)=(true,true) := by rw [tail_step w n (le_refl _),end1]; rfl
    refine ⟨?_,fun bad=>by cases bad⟩
    rintro ⟨k,b⟩
    have far:=b (-((n+1+k:Nat):Int)) (Or.inl (by omega))
    have dark:=constant_tail w (n:=n+1) (by dsimp [n]; omega) true next k
    change (state w (-(-((n+1+k:Nat):Int))).toNat).1=false at far
    simpa only [neg_neg,Int.toNat_natCast,dark] using far


/-- A marker choice is indexed by the subset of sites colored black. -/
def cube {m : Nat} (s : Finset (Fin m)) : List Bool :=
  guarded (List.ofFn (fun i=>decide (i∈s)))

theorem cube_image {m : Nat} (s : Finset (Fin m)) : finiteImage (cube s) ↔ s=∅ := by
  rw [cube,guarded_image]
  simp [List.any_eq_false, List.mem_ofFn,Finset.eq_empty_iff_forall_notMem]

/-- A multilinear polynomial over F₂ is specified by its nonzero monomials.
On a black-site assignment s, a monomial t evaluates to one exactly when t⊆s. -/
def monomial {m : Nat} (t s : Finset (Fin m)) : ZMod 2 := if t⊆s then 1 else 0

def eval {m : Nat} (terms : Finset (Finset (Fin m))) (s : Finset (Fin m)) : ZMod 2 :=
  ∑ t ∈ terms, monomial t s

private theorem monomial_sum {m : Nat} (t : Finset (Fin m)) :
    ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset, monomial t s =
      if t=Finset.univ then 1 else 0 := by
  classical
  simp only [monomial,←Finset.sum_filter,←Finset.Icc_eq_filter_powerset,
    Finset.sum_const,Finset.card_Icc_finset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_pow]
  by_cases eq : t=Finset.univ
  · subst t
    simp
  · have lt : t.card<m := by
      have sub:=Finset.ssubset_univ_iff.mpr eq
      simpa using Finset.card_lt_card sub
    simp [eq,show m-t.card≠0 by omega, show (2:ZMod 2)=0 by decide]

/-- The top-degree monomial occurs in *every* multilinear F₂ expression for
exact finite ancestry on the m-marker cube, for every m. -/
theorem full_degree (m : Nat) (terms : Finset (Finset (Fin m)))
    (rep : ∀ s, (finiteImage (cube s) → eval terms s=1) ∧ (¬finiteImage (cube s) → eval terms s=0)) :
    (Finset.univ : Finset (Fin m)) ∈ terms := by
  classical
  let assignments := (Finset.univ : Finset (Fin m)).powerset
  have total : ∑ s ∈ assignments, eval terms s = 1 := by
    have point (s : Finset (Fin m)) : eval terms s=if s=∅ then 1 else 0 := by
      by_cases e : s=∅
      · simpa [e] using (rep s).1 ((cube_image s).mpr e)
      · simpa [e] using (rep s).2 (fun yes=>e ((cube_image s).mp yes))
    simp [point,assignments]
  by_contra absent
  have zero : ∑ s ∈ assignments,eval terms s=0 := by
    simp only [eval,Finset.sum_comm (s:=assignments) (t:=terms)]
    apply Finset.sum_eq_zero
    intro t hit
    have diff : t≠Finset.univ := by rintro rfl; exact absent hit
    simp only [assignments,monomial_sum,diff,ite_false]
  exact (by decide : (0:ZMod 2)≠1) (zero.symm.trans total)

/-- Prescribing arbitrarily many zero marker blocks on both ends leaves the
entire obstruction in the freely chosen interior. -/
theorem padded (collar : Nat) (bits : List Bool) :
    finiteImage (guarded (List.replicate collar false ++ bits ++ List.replicate collar false)) ↔
      bits.any id=false := by
  rw [guarded_image]
  simp

/-- The same non-image with two black markers is a genuine finite Rule 150
output. The two marker cells are the response of adjacent input cells. -/
theorem rule150_difference :
    ¬finiteImage (guarded [true,true]) ∧
    ∃ v : Row, Bounded v ∧ SourceMemory.L v=target (guarded [true,true]) := by
  constructor
  · rw [guarded_image]; decide
  · let v : Row:=fun x=>decide (x= -1 ∨ x= -4 ∨ x= -5 ∨ x= -10)
    refine ⟨v,⟨10,fun z off=>decide_eq_false (by omega)⟩,?_⟩
    funext x
    by_cases off : x < -11 ∨ 0<x
    · have blank (q : Int) (lt : q < -10 ∨ -1<q) : v q=false := by
        exact decide_eq_false (by omega)
      simp only [SourceMemory.L,SourceMemory.three,blank (x-1) (by omega),
        blank x (by omega),blank (x+1) (by omega),Bool.xor_false]
      rcases off with west|east
      · have len : (guarded [true,true]).length=12 := rfl
        simp [target,show ¬0<x by omega,List.getElem?_eq_none
          (show (guarded [true,true]).length≤(-x).toNat by omega)]
      · simp [target,east]
    · push Not at off
      obtain ⟨lo,hi⟩:=off
      interval_cases x <;> decide

end Rule30Submission.AncestryDegree
