import HistoricFork

namespace Rule30Submission.HistoricFront

open Ruliology.CellularAutomata Rule30Jen LimitPair

/-- The two integer-time histories at x agree before a and split at a. -/
def First (U V : World) (x a : Int) : Prop :=
  (∀ t, t<a → U (t,x)=V (t,x)) ∧ U (a,x)≠V (a,x)

abbrev Obeys (U : World) := ∀ t x : Int,
  U (t+1,x)=rule (U (t,x-1)) (U (t,x)) (U (t,x+1))

private theorem recover {U : World} (law : Obeys U) (t x : Int) :
    U (t,x-1)=xor (U (t+1,x)) (U (t,x)||U (t,x+1)) := by
  rw [law]
  exact Rule30Realization.rule_left _ _ _

private theorem advance {U V : World} (u : Obeys U) (v : Obeys V)
    {x a : Int} (first : First U V x a)
    (east : ∀ t, t<a → U (t,x+1)=V (t,x+1)) : First U V (x-1) (a-1) := by
  constructor
  · intro t lt
    rw [recover u t x,recover v t x,first.1 _ (by omega),first.1 _ (by omega),east _ (by omega)]
  · intro same
    apply first.2
    have hu := u (a-1) x
    have hv := v (a-1) x
    rw [show a-1+1=a by omega] at hu hv
    rw [hu,hv,same,first.1 _ (by omega),east _ (by omega)]

/-- The first masked disagreement at phase s travels backwards along a
western characteristic at speed one. All times before arrival at each
given site agree. This uses the two original nonlinear evolutions. -/
theorem geometry {U V : World} (u : Obeys U) (v : Obeys V) (s : Int)
    (center : ∀ t, U (t,0)=V (t,0))
    (past : ∀ t, t<s → (U (t,0)||U (t,1))=(V (t,0)||V (t,1)))
    (fork : (U (s,0)||U (s,1))≠(V (s,0)||V (s,1))) :
    U (s,0)=false ∧ U (s,1)≠V (s,1) ∧
    ∀ n : Nat, First U V (-(n:Int)-1) (s-(n:Int)) := by
  have zero : U (s,0)=false := by
    cases eq : U (s,0) with
    | false => rfl
    | true => exact False.elim (fork (by rw [←center,eq]; rfl))
  have different : U (s,1)≠V (s,1) := by
    intro eq
    exact fork (by rw [center,eq])
  have atOne : First U V (-1) s := by
    constructor
    · intro t before
      rw [show (-1:Int)=0-1 by decide,recover u t 0,recover v t 0]
      simp only [Int.zero_add,center (t+1),past t before]
    · intro eq
      apply fork
      have hu := u s 0
      have hv := v s 0
      change U (s+1,0)=xor (U (s,-1)) (U (s,0)||U (s,1)) at hu
      change V (s+1,0)=xor (V (s,-1)) (V (s,0)||V (s,1)) at hv
      rw [center (s+1),hv,eq] at hu
      exact (Bool.xor_right_inj.mp hu).symm
  refine ⟨zero,different,?_⟩
  have claim (n : Nat) : First U V (-(n:Int)-1) (s-(n:Int)) ∧
      (∀ t, t<s-(n:Int) → U (t,-(n:Int))=V (t,-(n:Int))) := by
    induction n with
    | zero =>
      simpa using And.intro atOne (fun (t : Int) (_ : t<s) => center t)
    | succ n ih =>
      have down := advance u v ih.1 (by simpa using ih.2)
      rw [Nat.cast_succ,show -((n:Int)+1) = -(n:Int)-1 by omega,
        show s-((n:Int)+1) = s-(n:Int)-1 by omega]
      exact ⟨down,fun t h => ih.1.1 t (by omega)⟩
  exact fun n => (claim n).1

/-- A hypothetical periodic singleton center forces two limits of the same
singleton phase with a white opening and exactly located first arrivals at
every western site, witnessed on arbitrarily late finite singleton patches. -/
theorem singleton (N P : Nat) (pos : 0<P) (per : ∀ t≥N,cell (t+P) 0=cell t 0) :
    ∃ r : Fin P, ∃ U V : World, Sampled (N+r.val) P U ∧ Sampled (N+r.val) P V ∧
      (∀ t, U (t,0)=V (t,0)) ∧ U (0,0)=false ∧ U (0,1)≠V (0,1) ∧
      ∀ n : Nat, First U V (-(n:Int)-1) (-(n:Int)) := by
  obtain ⟨r,U,V,hu,hv,past,fork⟩ := HistoricFork.masked N P pos per
  have cent := PastDiscrepancy.same_phase_center pos (fun t h => per t (by omega)) hu hv
  obtain ⟨z,d,w⟩ := geometry (dynamics pos hu) (dynamics pos hv) 0 cent past fork
  refine ⟨r,U,V,hu,hv,cent,z,d,?_⟩
  simpa using w

/-- Two fully periodic observer traces cannot realize a first split after
an identical infinite past, as seen by stepping back one common period. -/
theorem periodic_masks_excluded {A B : Int → Bool} (s : Int) (p : Nat) (pos : 0<p)
    (a : ∀ t, A (t+p)=A t) (b : ∀ t, B (t+p)=B t)
    (past : ∀ t, t<s → A t=B t) : A s=B s := by
  have same := past (s-p) (by omega)
  have u := a (s-p)
  have v := b (s-p)
  rw [show s-(p:Int)+p=s by omega] at u v
  exact u.trans (same.trans v.symm)

end Rule30Submission.HistoricFront
