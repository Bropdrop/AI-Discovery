import IsolatorTrace
import CounterLift

namespace Rule30Submission.IsolatorPivot
open Polynomial Rule30Submission.IsolatorTrace Rule30Submission.MovingEval
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CounterLift Rule30Submission.Collision

private def flip (f : Nat→Bool) (a t : Nat) : Bool := if t=a then !(f t) else f t

private theorem bit_not (b : Bool) : bit (!b)=bit b+1 := by cases b <;> decide

/-- Changing one time value adds precisely the corresponding reverse coefficient. -/
theorem eval_flip (p : F[X]) (f : Nat→Bool) (C n : Nat) (hn : n≤C) :
    IsolatorTrace.eval p (flip f (C-n)) C=IsolatorTrace.eval p f C+p.coeff n := by
  classical
  unfold IsolatorTrace.eval
  calc
    _ = ∑ i ∈ Finset.range (C+1),
        (p.coeff i*bit (f (C-i))+(if i=n then p.coeff i else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have il := Finset.mem_range.mp hi
      by_cases e : i=n
      · subst i; simp [flip,bit_not,mul_add]
      · simp [flip,e,show C-i≠C-n by omega]
    _ = _ := by simp [Finset.sum_add_distrib,show n<C+1 by omega]

private theorem mismatch (a b : F) (h : a≠b) : a+1=b :=
  (by decide : ∀ a b : ZMod 2, a≠b → a+1=b) a b h

private theorem top_one (p : F[X]) (h : p≠0) : p.coeff p.natDegree=1 := by
  have nz : p.coeff p.natDegree≠0 := (leadingCoeff_ne_zero.mpr h)
  exact (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ nz

/-- Every prescribed set of answers is realized while retaining the chosen
    prefix. At degree n the only changed age is C−n, invisible to all earlier
    pivots. The filters may have any lower coefficients. -/
theorem surjective (C T : Nat) (ps : Finset F[X]) (target : F[X]→F) (f : Nat→Bool)
    (nz : ∀ p∈ps,p≠0)
    (unique_degree : ∀ p∈ps,∀ q∈ps,p.natDegree=q.natDegree → p=q)
    (room : ∀ p∈ps,p.natDegree+T<C) :
    ∃ g : Nat→Bool, (∀ t≤T,g t=f t) ∧
      ∀ p∈ps,IsolatorTrace.eval p g C=target p := by
  classical
  have partialSol (k : Nat) : ∃ g : Nat→Bool, (∀ t≤T,g t=f t) ∧
      ∀ p∈ps,p.natDegree<k → IsolatorTrace.eval p g C=target p := by
    induction k with
    | zero => exact ⟨f,fun _ _ => rfl,fun _ _ h => by omega⟩
    | succ n ih =>
      obtain ⟨g,agree,old⟩ := ih
      by_cases occupied : ∃ p∈ps,p.natDegree=n
      · obtain ⟨p,hp,deg⟩ := occupied
        have late : n+T<C := deg ▸ room p hp
        by_cases correct : IsolatorTrace.eval p g C=target p
        · refine ⟨g,agree,?_⟩
          intro q hq qdeg
          by_cases low : q.natDegree<n
          · exact old q hq low
          · have eq := unique_degree q hq p hp (by omega)
            simpa only [eq] using correct
        · refine ⟨flip g (C-n),fun t ht => ?_,?_⟩
          · simpa [flip,show t≠C-n by omega] using agree t ht
          · intro q hq qdeg
            rw [eval_flip _ _ _ _ (by omega)]
            by_cases low : q.natDegree<n
            · rw [coeff_eq_zero_of_natDegree_lt low,add_zero,old q hq low]
            · have eq := unique_degree q hq p hp (by omega)
              subst q
              rw [←deg,top_one p (nz p hp)]
              exact mismatch _ _ correct
      · refine ⟨g,agree,?_⟩
        intro q hq qdeg
        apply old q hq
        have ne : q.natDegree≠n := fun h => occupied ⟨q,hq,h⟩
        omega
  obtain ⟨g,hg,fit⟩ := partialSol (C+1)
  exact ⟨g,hg,fun p hp=>fit p hp (by have := room p hp; omega)⟩

private theorem eval_agree (p : F[X]) (f g : Nat→Bool) (C : Nat)
    (same : ∀ t≤C,f t=g t) : IsolatorTrace.eval p f C=IsolatorTrace.eval p g C := by
  unfold IsolatorTrace.eval
  apply Finset.sum_congr rfl
  intro i _
  rw [same _ (Nat.sub_le ..)]

/-- All times through C of a prescribed continuation have a bounded genuine
    Rule 30 realization, with modifications only in the initial interval [−C,−T). -/
theorem program (C T : Nat) (g : Nat→Bool) (start : ∀ t≤T,g t=cell t 0) :
    ∃ v : Row, Bounded v ∧
      (∀ x : Int,x < -(C:Int) ∨ -(T:Int)≤x → v x=seed x) ∧
      (∀ t≤C,evol v t 0=g t) := by
  have baseline : conf seed (fun t=>cell t 0)=seed := by
    apply Rule30Realization.unique
    · exact (realize seed _).1
    · intro t; rw [(realize seed _).2,evol_seed]
  have east (x : Int) (hx : -(T:Int)≤x) : conf seed g x=seed x := by
    by_cases pos : 1≤x
    · exact (realize seed g).1 x pos
    · rw [←congrFun baseline x]
      simp only [conf,ite_eq_right pos]
      apply lc_congr
      intro t ht
      exact start t (by omega)
  let v : Row := fun x=>if x < -(C:Int) then seed x else conf seed g x
  have keep (x : Int) (hx : x < -(C:Int) ∨ -(T:Int)≤x) : v x=seed x := by
    dsimp [v]
    split
    · rfl
    · exact east x (by omega)
  refine ⟨v,⟨C,?_⟩,keep,?_⟩
  · intro x hx
    rw [keep x (by omega)]
    exact decide_eq_false (by omega)
  · intro t ht
    rw [←(realize seed g).2 t]
    apply light
    intro x hx _
    exact ite_eq_right (by omega)

theorem finite_west (C T : Nat) (ps : Finset F[X]) (target : F[X]→F)
    (nz : ∀ p∈ps,p≠0)
    (unique_degree : ∀ p∈ps,∀ q∈ps,p.natDegree=q.natDegree → p=q)
    (room : ∀ p∈ps,p.natDegree+T<C) :
    ∃ v : Row, Bounded v ∧
      (∀ x : Int,x < -(C:Int) ∨ -(T:Int)≤x → v x=seed x) ∧
      (∀ t≤T,evol v t 0=cell t 0) ∧
      ∀ p∈ps,IsolatorTrace.eval p (fun t=>evol v t 0) C=target p := by
  obtain ⟨g,agree,fit⟩ := surjective C T ps target (fun t=>cell t 0) nz unique_degree room
  obtain ⟨v,bounded,keep,matchC⟩ := program C T g agree
  refine ⟨v,bounded,keep,?_,?_⟩
  · intro t ht
    rw [←evol_seed]
    apply light
    intro x lo _
    exact keep x (Or.inr (by omega))
  · intro p hp
    rw [eval_agree _ _ g C matchC,fit p hp]

end Rule30Submission.IsolatorPivot
