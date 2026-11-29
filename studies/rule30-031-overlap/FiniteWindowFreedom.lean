import R031

namespace Rule30Submission.FiniteWindowFreedom
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision Rule30Submission.CounterLift

def Box (m h : Nat) (u : Row) := ∀ x : Int, x < -(m:Int) ∨ (h:Int)<x → u x=false

def east (h : Nat) (u : Row) (i : Fin h) := u ((i.val+1:Nat):Int)

def Window (m : Nat) (f : Nat→Bool) (u : Row) := ∀ t≤m, evol u t 0=f t

private def right {h : Nat} (w : Fin h→Bool) (x : Int) : Bool :=
  if bound_ : 1≤x ∧ x≤(h:Int) then w ⟨(x-1).toNat,by omega⟩ else false

private theorem inside {h : Nat} (w : Fin h→Bool) (i : Fin h) :
    right w ((i.val+1:Nat):Int)=w i := by
  have bound_ : 1≤((i.val+1:Nat):Int) ∧ ((i.val+1:Nat):Int)≤(h:Int) := by omega
  simp only [right,dite_eq_left bound_]
  exact congrArg w (Fin.ext (by simp))

private theorem east_agrees {m h : Nat} {u : Row} (w : Fin h→Bool)
    (box_ : Box m h u) (word : east h u=w) (x : Int) (pos : 1≤x) : right w x=u x := by
  by_cases far : (h:Int)<x
  · rw [right,dite_eq_right (by omega),box_ _ (Or.inr far)]
  · let i : Fin h := ⟨(x-1).toNat,by omega⟩
    have ix : ((i.val+1:Nat):Int)=x := by dsimp [i]; omega
    rw [←ix,inside]
    exact (congrFun word i).symm

/-- The m+1 center samples and h eastern initial bits uniquely specify
    the complete seed inside [−m,h], with white background outside. -/
theorem unique_seed (m h : Nat) (f : Nat→Bool) (w : Fin h→Bool) :
    ∃! u : Row,Box m h u ∧ Window m f u ∧ east h u=w := by
  let full := conf (right w) f
  let v : Row := fun x=>if x < -(m:Int) then false else full x
  have right_ (x : Int) (pos : 1≤x) : v x=right w x := by
    simp only [v,ite_eq_right (by omega : ¬x < -(m:Int))]
    exact (realize _ _).1 x pos
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · intro x out
    rcases out with left_|far
    · exact ite_eq_left left_
    · rw [right_ _ (by omega),right,dite_eq_right (by omega)]
  · intro t tm
    rw [←(realize (right w) f).2 t]
    apply light
    intro z l r
    exact ite_eq_right (by omega)
  · funext i
    exact (right_ _ (by omega)).trans (inside w i)
  · rintro u ⟨box_,time_,word⟩
    let g (t : Nat) := evol u t 0
    have recovered : conf (right w) g=u := by
      apply Rule30Realization.unique
      · intro x pos
        exact ((realize _ _).1 x pos).trans (east_agrees w box_ word x pos)
      · exact (realize _ _).2
    funext x
    by_cases far : x < -(m:Int)
    · rw [box_ x (Or.inl far)]
      exact (ite_eq_left far).symm
    by_cases pos : 1≤x
    · exact (east_agrees w box_ word x pos).symm.trans (right_ x pos).symm
    · rw [←congrFun recovered x]
      simp only [v,full,ite_eq_right far,conf,ite_eq_right pos]
      apply lc_congr
      intro t ht
      exact time_ t (by omega)

/-- All boxed seeds matching the requested center window, with no
    constraint on their h initial eastern bits. -/
abbrev Compatible (m h : Nat) (f : Nat→Bool) := {u : Row // Box m h u ∧ Window m f u}

noncomputable def eastern_equiv (m h : Nat) (f : Nat→Bool) :
    Compatible m h f ≃ (Fin h→Bool) := by
  let proj (u : Compatible m h f) := east h u.val
  apply Equiv.ofBijective proj
  constructor
  · intro u v same
    obtain ⟨a,data,only_⟩:=unique_seed m h f (proj u)
    apply Subtype.ext
    exact (only_ u.val ⟨u.property.1,u.property.2,rfl⟩).trans
      (only_ v.val ⟨v.property.1,v.property.2,same.symm⟩).symm
  · intro w
    obtain ⟨a,⟨box_,time_,word⟩,_⟩:=unique_seed m h f w
    exact ⟨⟨a,box_,time_⟩,word⟩

theorem count (m h : Nat) (f : Nat→Bool) :
    Nat.card (Compatible m h f)=2^h := by
  rw [Nat.card_congr (eastern_equiv m h f)]
  simp

/-- An arbitrary phase of any positive-period word gives the same exact
    finite-horizon count. The word is prescribed only through age m. -/
theorem periodic_window (m h P a : Nat) (pos : 0<P) (v : Fin P→Bool) :
    Nat.card (Compatible m h (fun t=>v ⟨(a+t)%P,Nat.mod_lt _ pos⟩))=2^h :=
  count m h _

end Rule30Submission.FiniteWindowFreedom
