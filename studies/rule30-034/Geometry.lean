import ProbeKernel

namespace Rule30Submission.Geometry
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission ProbeKernel SeedInvariant Rule30Submission.Collision

/-- Diameter is imposed separately on each local reading. A test is an XOR
of arbitrarily many readings and may address the entire occupied row. -/
def Local {m : Nat} (D : Nat) (tests : Fin m→List Probe) :=
  ∀ j p,p∈tests j → ∃ l : Int, ∀ x,touches p x → l≤x ∧ x≤l+D

private def site {m : Nat} (H W D : Nat) (i : Fin (m+1)) : Int :=
  ((H+W+1+i.val*(D+1):Nat):Int)

private theorem apart {m : Nat} (D H W : Nat) (tests : Fin m→List Probe)
    (small : Local D tests) : Separated (site (m:=m) H W D) tests := by
  intro j p mem i l first_ second_
  obtain ⟨a,span⟩:=small j p mem
  have hi:=span _ first_
  have hl:=span _ second_
  have far (n k : Fin (m+1)) (lt : n.val<k.val) :
      site H W D n+D < site H W D k := by
    have large:=Nat.mul_le_mul_right (D+1) (show n.val+1≤k.val by omega)
    rw [Nat.succ_mul] at large
    have good : H+W+1+n.val*(D+1)+D < H+W+1+k.val*(D+1) := by omega
    dsimp only [site]; exact_mod_cast good
  apply Fin.ext
  rcases lt_trichotomy i.val l.val with lt|eq|gt
  · have := far i l lt; omega
  · exact eq
  · have := far l i gt; omega

private theorem right_edge (a : Nat) : cell a a=true := by
  simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero a

private theorem later (a h : Nat) (x : Int) : evol (cell a) h x=cell (a+h) x := by
  have e : evol seed a=cell a:=funext (evol_seed a)
  rw [←e,←CounterLift.shift,evol_seed]

private theorem bounded_site {r : Row} {lo hi x : Int} (box : Hull r lo hi) (on : r x=true) :
    lo≤x ∧ x≤hi := by
  by_contra! outside
  by_cases lt : x<lo
  · exact Bool.false_ne_true ((box.2.2 x (Or.inl lt)).symm.trans on)
  · exact Bool.false_ne_true ((box.2.2 x (Or.inr (outside (by omega)))).symm.trans on)

private theorem clock_parameters {v : Row} {A s : Nat} {y : Int} (box : Hull v (-(A:Int)) A)
    (eq : ∀ x,v x=cell s (x-y)) : s=A ∧ y=0 := by
  have left_ := bounded_site (x:=y-s) box (by rw [eq,show y-(s:Int)-y= -(s:Int) by omega,cell_left_edge])
  have right_ := bounded_site (x:=y+s) box (by rw [eq,show y+(s:Int)-y=(s:Int) by omega,right_edge])
  have solo : Hull (cell s) (-(s:Int)) s :=
    ⟨cell_left_edge s,right_edge s,fun z out=>out.elim (cell_eq_false_of_lt s z) (Rule30Diagonals.cell_eq_false_of_gt s z)⟩
  have l:=bounded_site solo ((eq (-(A:Int))).symm.trans box.1)
  have r:=bounded_site solo ((eq (A:Int)).symm.trans box.2.1)
  omega

/-- At a sufficiently large but fixed singleton age, every collection of m
parity tests of arbitrary diameter-D local spacetime readings has a finite
non-singleton shadow. The tests may be chosen AFTER the age and can cover the
entire row. The central spacetime box and both expanding outer collars agree,
and a rightmost discrepancy persists forever at a fixed depth from the edge. -/
theorem compensated (m D H W R A : Nat)
    (room : H+W+1+m*(D+1)+R<A) (tests : Fin m→List Probe) (small : Local D tests) :
    ∃ w : Row, Hull w (-(A:Int)) A ∧ Outside w ∧
      (∀ j,parity w (tests j)=parity (cell A) (tests j)) ∧
      (∀ t≤H,∀ x : Int,-(W:Int)≤x → x≤W → evol w t x=cell (A+t) x) ∧
      (∀ t : Nat,∀ x : Int,x≤ -(A:Int)-t+R ∨ (A:Int)+t-R≤x → evol w t x=cell (A+t) x) ∧
      ∃ q : Int,(H:Int)+W<q ∧ q<(A:Int)-R ∧ ∀ t : Nat,
        evol w t (q+t)≠cell (A+t) (q+t) ∧ ∀ x,q+t<x → evol w t x=cell (A+t) x := by
  classical
  let pos : Fin (m+1)→Int := site H W D
  let hi : Int := ((H+W+1+m*(D+1):Nat):Int)
  obtain ⟨bits,⟨i,active⟩,quiet⟩ := kernel (cell A) pos tests (apart _ _ _ _ small)
  let w:=toggle (cell A) pos bits
  have bounds (j : Fin (m+1)) : (H:Int)+W<pos j ∧ pos j≤hi := by
    have lim:=Nat.mul_le_mul_right (D+1) (show j.val≤m by have :=j.isLt; omega)
    have left_ : H+W<H+W+1+j.val*(D+1) := by omega
    have right_ : H+W+1+j.val*(D+1)≤H+W+1+m*(D+1) := by omega
    dsimp only [pos,site,hi]; exact ⟨by exact_mod_cast left_,by exact_mod_cast right_⟩
  have exterior (x : Int) (out : x≤(H:Int)+W ∨ hi<x) : w x=cell A x := by
    have no : ¬∃ j,pos j=x ∧ bits j=true := by
      rintro ⟨j,rfl,_⟩; have := bounds j; omega
    simp [w,toggle,no]
  have split : w (pos i)≠cell A (pos i) := by
    have on : ∃ j,pos j=pos i ∧ bits j=true := ⟨i,rfl,active⟩
    simp [w,toggle,on]
  have large : hi+R<A := by dsimp only [hi]; exact_mod_cast room
  have hull : Hull w (-(A:Int)) A := by
    refine ⟨(exterior _ (Or.inl (by omega))).trans (cell_left_edge A),
      (exterior _ (Or.inr (by omega))).trans (right_edge A),?_⟩
    intro x out
    rcases out with lo|up
    · exact (exterior x (Or.inl (by omega))).trans (cell_eq_false_of_lt A x lo)
    · exact (exterior x (Or.inr (by omega))).trans (Rule30Diagonals.cell_eq_false_of_gt A x up)
  obtain ⟨q,cap,front⟩ := last_difference w (cell A) hi (fun x h=>exterior x (Or.inr h)) ⟨_,split⟩
  refine ⟨w,hull,?_,quiet,?_,?_,q,?_,by omega,?_⟩
  · rintro ⟨h,s,y,eq⟩
    obtain ⟨_,old⟩ := (orbit_test w _ _ hull h s y).1 eq
    obtain ⟨age,zero⟩:=clock_parameters hull old
    exact split (by simpa only [age,zero,Int.sub_zero] using old (pos i))
  · intro t ht x western eastern
    rw [←later]
    exact CounterLift.light _ _ _ _ (fun z _ upper=>exterior z (Or.inl (by omega)))
  · intro t x out
    rw [←later]
    apply CounterLift.light
    intro z lo up
    apply exterior
    rcases out with l|r
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · by_contra! le
    have e := (front 0).1
    exact e (by simpa only [Nat.cast_zero,Int.add_zero,evol] using exterior q (Or.inl le))
  · intro t
    simpa only [later] using front t

end Rule30Submission.Geometry
