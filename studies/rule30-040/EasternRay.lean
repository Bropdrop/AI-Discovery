import EasternFront
import Timing

namespace Rule30Submission.EasternRay
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.EasternFront

/-- Exact Boolean product on the earliest east-to-mask characteristic. The
factor at the last tick is the center itself. Arbitrary differing bits can
lie beyond the first differing site; no choice of them changes this result. -/
theorem first_arrival {u v : Half} (hu : Step u) (hv : Step v) (h : Nat)
    (clock : ∀s≤h,u s 0=v s 0) (init : First u v 0 (h+1)) :
    (∀t<h, mask u t=mask v t) ∧
    (mask u h≠mask v h ↔ ∀t≤h,u t (h-t)=false) := by
  have cone (t j : Nat) (bound : t+j≤h) : u t j=v t j := by
    induction t generalizing j with
    | zero => exact init.2.1 j (by omega)
    | succ t ih =>
      cases j with
      | zero => exact clock _ (by omega)
      | succ j => rw [hu,hv,ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]
  have ray (t j : Nat) (diag : t+j=h) :
      (u t (j+1)≠v t (j+1) ↔ ∀ s<t,u s (h-s)=false) := by
    induction t generalizing j with
    | zero => simp only [Nat.zero_add] at diag; subst j; exact iff_of_true init.2.2 (by omega)
    | succ t ih =>
      have prior:=ih (j+1) (by omega)
      rw [hu,hv,←cone t j (by omega),←cone t (j+1) (by omega)]
      have gate : ∀a b c f : Bool, (rule a b c≠rule a b f) ↔ b=false ∧ c≠f := by decide
      rw [gate,prior]
      constructor
      · rintro ⟨open_,old⟩ s small
        by_cases earlier:s<t
        · exact old s earlier
        · rw [show s=t by omega,show h-t=j+1 by omega];exact open_
      · intro every
        exact ⟨by simpa only [show h-t=j+1 by omega] using every t (by omega),fun s hs=>every s (by omega)⟩
  refine ⟨fun t lt=>by rw [mask,mask,clock t (by omega),cone t 1 (by omega)],?_⟩
  have signal:=ray h 0 (by omega)
  unfold mask
  rw [←clock h le_rfl]
  have gate : ∀a b c : Bool,((a||b)≠(a||c)) ↔ a=false ∧ b≠c := by decide
  rw [gate,signal]
  constructor
  · rintro ⟨atEnd,else_⟩ t small
    by_cases under:t<h
    · exact else_ t under
    · simpa [show t=h by omega] using atEnd
  · intro all_
    exact ⟨by simpa using all_ h le_rfl,fun t ht=>all_ t (by omega)⟩

/-- Driven eastern half cut out of an actual physical evolution. -/
def half (x : Int→Bool) (p : Int) : Half := fun t j=>evol x t (p+j)

theorem physical_step (x : Int→Bool) (p : Int) : Step (half x p) := by
  intro t j
  change rule (evol x t (p+((j+1:Nat):Int)-1)) (evol x t (p+((j+1:Nat):Int))) (evol x t (p+((j+1:Nat):Int)+1))=_
  simp only [half,show p+((j+1:Nat):Int)-1=p+j by omega,show p+((j+1:Nat):Int)+1=p+(j+2:Nat) by omega]

/-- Exact necessary east-front budget for a first WESTERN row discrepancy of
depth h+1. The only observed input is agreement of the two center traces up
to h+1. All charges are computed from the original genuine nonlinear updates. -/
theorem compensation (x y : Int→Bool) (p : Int) (h : Nat)
    (west : Timing.westAt x y p 0 (h+1))
    (clock : ∀s≤h+1,evol x s p=evol y s p) :
    ∃d : Nat→Nat,(∀t≤h, First (half x p) (half y p) t (d t)) ∧ d h=1 ∧
      evol x h p=false ∧ d 0+(∑t∈Finset.range h,charge (half x p) (half y p) t (d t))≤h+1 := by
  obtain ⟨_,split_⟩:=(Timing.first_iff x y p h clock).mpr west
  have realMask (v : Int→Bool) : mask (half v p) h=orCol v p h := by simp [mask,half,orCol]
  have different : mask (half x p) h≠mask (half y p) h := by simpa only [realMask] using split_
  obtain ⟨d,all_,right,white,lower⟩:=budget (physical_step x p) (physical_step y p) h
    (fun t ht=>by simpa [half] using clock t (by omega)) different
  exact ⟨d,all_,right,by simpa [half] using white,lower⟩

/-- At matched starting radii one common-center comparison is decided entirely
by the gates strictly inside the two initial radial discrepancies. Exact western
and eastern launching rows can therefore disqualify a proposed continuation. -/
theorem balanced (x y : Int→Bool) (p : Int) (h : Nat)
    (west : Timing.westAt x y p 0 (h+1))
    (east : First (half x p) (half y p) 0 (h+1))
    (clock : ∀s≤h,evol x s p=evol y s p) :
    evol x (h+1) p=evol y (h+1) p ↔ ∀s≤h, evol x s (p+(h-s:Nat))=false := by
  have r:=first_arrival (physical_step x p) (physical_step y p) h
    (fun s hs=>by simpa [half] using clock s hs) east
  have w:=Timing.alternatives x y p h west clock
  rw [←w.2]
  simpa [half,mask,orCol] using r.2

end Rule30Submission.EasternRay
