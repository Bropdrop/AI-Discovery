import Ruliology.CellularAutomata.Rule30FiniteMaskedJen
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

namespace Rule30Submission.BranchAncestry
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen

/-- Determine the two finite western triangles for possibly different initial rows. -/
private theorem recover (x y : Int→Bool) (p : Int) (m : Nat)
    (center : ∀ t≤m,evol x t p=evol y t p)
    (masks : ∀ t<m,orCol x p t=orCol y p t) :
    ∀ k s : Nat,s+k≤m → evol x s (p-k)=evol y s (p-k) ∧
      (s+k<m → orCol x (p-k) s=orCol y (p-k) s) := by
  intro k
  induction k with
  | zero => intro s cap; simpa using And.intro (center s (by omega)) (masks s)
  | succ k ih =>
    intro s cap
    have first : evol x s (p-(k+1:Nat))=evol y s (p-(k+1:Nat)) := by
      rw [show p-((k+1:Nat):Int)=p-(k:Int)-1 by omega,evol_left',evol_left',
        (ih (s+1) (by omega)).1,(ih s (by omega)).2 (by omega)]
    refine ⟨first,fun _=>?_⟩
    rw [orCol,orCol,first,show p-((k+1:Nat):Int)+1=p-(k:Int) by omega,(ih s (by omega)).1]

/-- The first different mask, with a common center through the next tick,
forces the first different launch cell west of the center at exactly
one more lattice site than its time offset. -/
theorem first (x y : Int→Bool) (p : Int) (h : Nat)
    (center : ∀ t≤h+1,evol x t p=evol y t p)
    (past : ∀ t<h,orCol x p t=orCol y p t)
    (fork : orCol x p h≠orCol y p h) :
    (∀ j : Nat,j≤h → x (p-j)=y (p-j)) ∧ x (p-(h+1:Nat))≠y (p-(h+1:Nat)) := by
  have same (j : Nat) (cap : j≤h) : x (p-j)=y (p-j) :=
    (recover x y p h (fun t ht=>center t (by omega)) past j 0 (by omega)).1
  refine ⟨same,fun outer=>?_⟩
  have triangle (s : Nat) : ∀ j : Nat,s+j≤h+1 → evol x s (p-j)=evol y s (p-j) := by
    induction s with
    | zero =>
      intro j cap
      by_cases last : j=h+1
      · subst j; exact outer
      · exact same _ (by omega)
    | succ s ih =>
      intro j cap
      cases j with
      | zero => simpa using center (s+1) (by omega)
      | succ j =>
        rw [evol,evol,show p-((j+1:Nat):Int)-1=p-((j+2:Nat):Int) by omega,
          show p-((j+1:Nat):Int)+1=p-(j:Int) by omega,
          ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
  have eq:=triangle h 1 (by omega)
  change evol x h (p-1)=evol y h (p-1) at eq
  rw [evol_left',evol_left',center (h+1) le_rfl] at eq
  exact fork (Bool.xor_right_inj.mp eq)

abbrev Word (n : Nat) := Fin n→Bool

/-- The western sites at the characteristic feet of the first potential split
of each equal-length loop block. -/
def signature {n : Nat} (row : Word n→Int→Bool) (p : Int) (L h : Nat)
    (w : Word n) (i : Fin n) : Bool := row w (p-(i.val*L+h+1:Nat))

/-- If every concatenation of n binary loop choices is physically realized
at one coordinate with one prescribed center prefix, their initial bits at
the n indicated western depths form the entire Boolean cube. The eastern
rays, the initial western rays, and the sites beyond those depths are free. -/
theorem cube (n L h : Nat) (inside : h<L) (p : Int)
    (label : Bool→Nat→Bool)
    (before_ : ∀ s<h,label false s=label true s) (split_ : label false h≠label true h)
    (row : Word n→Int→Bool)
    (clock : ∀ u v t,t≤n*L → evol (row u) t p=evol (row v) t p)
    (reads : ∀ w (i : Fin n) s,s<L → orCol (row w) p (i.val*L+s)=label (w i) s) :
    Function.Bijective (signature row p L h) := by
  apply Finite.injective_iff_bijective.mp
  intro u v eq
  have labels (i : Fin n) (s : Nat) (prior : s<h) : label (u i) s=label (v i) s := by
    have e:=before_ s prior
    cases u i <;> cases v i <;> simp_all
  have lengthpos : 0<L:=by omega
  have induction_ (k : Nat) : ∀ i : Fin n,i.val<k → u i=v i := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro i lt
      by_cases previous : i.val<k
      · exact ih i previous
      have index : i.val=k:=by omega
      by_contra ne
      have lastlt : i.val*L+h<n*L := by
        have bound:=Nat.mul_le_mul_right L (show i.val+1≤n by omega)
        rw [Nat.succ_mul] at bound
        omega
      have common (t : Nat) (early : t < i.val*L+h) : orCol (row u) p t=orCol (row v) p t := by
        have cap : t/L ≤ i.val := by
          apply Nat.le_of_lt_succ
          apply (Nat.div_lt_iff_lt_mul lengthpos).mpr
          rw [Nat.succ_mul];omega
        let j : Fin n:=⟨t/L,by omega⟩
        let s:=t%L
        have room : s<L:=Nat.mod_lt _ lengthpos
        have pos : j.val*L+s=t:=by
          dsimp [j,s]
          rw [Nat.mul_comm];exact Nat.div_add_mod _ _
        rw [←pos,reads u j s room,reads v j s room]
        by_cases earlier : j.val < i.val
        · rw [ih j (by omega)]
        · have same : j=i:=Fin.ext (by dsimp [j] at *;omega)
          have small : s<h:=by rw [same] at pos;omega
          exact labels j s small
      have fork : orCol (row u) p (i.val*L+h)≠orCol (row v) p (i.val*L+h) := by
        rw [reads u i h inside,reads v i h inside]
        cases eu:u i <;> cases ev:v i <;> simp_all [ne_comm]
      have diff:=(first (row u) (row v) p (i.val*L+h)
        (fun t ht=>clock u v t (by omega)) common fork).2
      exact diff (congrFun eq i)
  exact funext (fun i=>induction_ n i i.isLt)

/-- In particular one and the same genuine launch has a black cell at every
indicated depth; using a different witness for each depth is unnecessary. -/
theorem simultaneous (n L h : Nat) (inside : h<L) (p : Int)
    (label : Bool→Nat→Bool)
    (before_ : ∀ s<h,label false s=label true s) (split_ : label false h≠label true h)
    (row : Word n→Int→Bool)
    (clock : ∀ u v t,t≤n*L → evol (row u) t p=evol (row v) t p)
    (reads : ∀ w (i : Fin n) s,s<L → orCol (row w) p (i.val*L+s)=label (w i) s) :
    ∃ w,∀ i : Fin n,row w (p-(i.val*L+h+1:Nat))=true := by
  obtain ⟨w,eq⟩:=(cube n L h inside p label before_ split_ row clock reads).2 (fun _=>true)
  exact ⟨w,fun i=>congrFun eq i⟩

private theorem restart (a : Nat) : ∀ t p,evol (cell a) t p=cell (a+t) p := by
  intro t
  induction t with
  | zero => simp [evol]
  | succ t ih => intro p;rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

/-- For actual singleton launches through age A, at most 2^k binary signatures
can occur before depth kL+h+1 is in the light cone. Any remaining choices
need distinct ages at or after that threshold, strengthening the ordinary
pigeonhole bound by the cost of the western characteristic. -/
theorem singleton_deadline (n L h k A : Nat) (inside : h<L) (cut : k≤n)
    (label : Bool→Nat→Bool) (before_ : ∀ s<h,label false s=label true s)
    (split_ : label false h≠label true h) (age : Word n→Nat) (byAge : ∀ w,age w≤A)
    (clock : ∀ u v t,t≤n*L → cell (age u+t) 0=cell (age v+t) 0)
    (reads : ∀ w (i : Fin n) s,s<L →
      (cell (age w+(i.val*L+s)) 0 || cell (age w+(i.val*L+s)) 1)=label (w i) s) :
    2^n ≤ 2^k + (A-(k*L+h)) := by
  classical
  let row (w : Word n):=cell (age w)
  have bij:=cube n L h inside 0 label before_ split_ row
    (fun u v t ht=>by simpa [row,restart] using clock u v t ht)
    (fun w i s hs=>by simpa [row,orCol,restart] using reads w i s hs)
  let cutoff:=k*L+h
  let small (w : Word n) : Word k:=fun j=>signature row 0 L h w ⟨j.val,by omega⟩
  have blank (w : Word n) (tame : age w≤cutoff) (i : Fin n) (after_ : k ≤ i.val) :
      signature row 0 L h w i=false := by
    have bound:=Nat.mul_le_mul_right L after_
    apply cell_eq_false_of_lt
    dsimp [cutoff] at tame
    omega
  let code (w : Word n) : Word k ⊕ Fin (A-cutoff):=
    if small_ : age w≤cutoff then Sum.inl (small w)
    else Sum.inr ⟨age w-(cutoff+1),by have := byAge w;omega⟩
  have inj : Function.Injective code := by
    intro u v eq
    by_cases a:age u≤cutoff <;> by_cases b:age v≤cutoff
    · have e : small u=small v:=by simpa [code,a,b] using eq
      apply bij.1
      funext i
      by_cases cap : i.val<k
      · exact congrFun e ⟨i.val,cap⟩
      · rw [blank u a i (by omega),blank v b i (by omega)]
    · simp [code,a,b] at eq
    · simp [code,a,b] at eq
    · have same : age u-(cutoff+1)=age v-(cutoff+1) := by
        have e := Sum.inr.inj (show Sum.inr (α:=Word k)
          (⟨age u-(cutoff+1),by have := byAge u;omega⟩:Fin (A-cutoff))=
          Sum.inr ⟨age v-(cutoff+1),by have := byAge v;omega⟩ from by simpa [code,a,b] using eq)
        exact congrArg Fin.val e
      have ageEq : age u=age v:=by omega
      apply bij.1
      funext i
      change cell (age u) _=cell (age v) _
      rw [ageEq]
  have := Fintype.card_le_of_injective code inj
  simpa [Word,cutoff,Fintype.card_fun] using this

end Rule30Submission.BranchAncestry
