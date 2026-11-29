import R034
import Preload

namespace Rule30Submission.MaskDelay
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Preload

/-- A finite eastern cone of the driven system coincides with a full-line
orbit whenever the starting eastern bits and the boundary readings agree. -/
private theorem cone (f : Int → Bool) (a : Nat → Bool) (T H : Nat)
    (edge : ∀ t≤H, a (T+t)=evol f t 0)
    (start : ∀ j, 0<j → j≤H+1 → site blank a T j=f (j:Int)) :
    ∀ t≤H, ∀ j, j+t≤H+1 → site blank a (T+t) j=evol f t (j:Int) := by
  intro t
  induction t with
  | zero =>
    intro cap j room
    cases j with
    | zero => exact edge 0 cap
    | succ j => exact start (j+1) (by omega) (by omega)
  | succ t ih =>
    intro cap j room
    cases j with
    | zero => exact edge (t+1) cap
    | succ j =>
      rw [show T+(t+1)=T+t+1 by omega,Preload.tick]
      rw [ih (by omega) j (by omega),ih (by omega) (j+1) (by omega),ih (by omega) (j+2) (by omega)]
      change rule _ _ _ = rule (evol f t (((j+1:Nat):Int)-1)) _ (evol f t (((j+1:Nat):Int)+1))
      rw [show ((j+1:Nat):Int)-1=(j:Int) by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

private theorem early (f : Int→Bool) (h t j : Nat) (lt : j+t<h+1) :
    evol (Incoming.flip f ((h+1:Nat):Int)) t (j:Int)=evol f t (j:Int) := by
  apply CounterLift.light
  intro z _ hi
  exact ite_eq_right (show z≠((h+1:Nat):Int) by omega)

/-- For every prescribed initial driver prefix and every delay H=36n,
two initially white eastern halves can enter the same fixed period-36
driver. Their rows at restart differ at exactly H+1. Their masked first
neighbors are equal through H-1 and differ at tick H, a white phase. -/
theorem delayed (prelude : Nat→Bool) (p n : Nat) :
    let H := 36*n
    let T := p+(H+1)
    ∃ a b : Nat→Bool,
      (∀ t<p,a t=prelude t ∧ b t=prelude t) ∧
      (∀ t,a (T+t)=RayEther.field t 0 ∧ b (T+t)=RayEther.field t 0) ∧
      (∀ j,0<j → (site blank a T j≠site blank b T j ↔ j=H+1)) ∧
      (∀ t<H,Mask blank a (T+t)=Mask blank b (T+t)) ∧
      a (T+H)=false ∧ b (T+H)=false ∧ Mask blank a (T+H)≠Mask blank b (T+H) := by
  dsimp only
  let H:=36*n
  let T:=p+(H+1)
  let f:=RayEther.field 0
  let g:=Incoming.flip f ((H+1:Nat):Int)
  let c:=fun t=>RayEther.field t 0
  obtain ⟨a,pa,ca,ra⟩:=steer_before p (H+1) T le_rfl prelude c (fun i=>f ((i.val+1:Nat):Int))
  obtain ⟨b,pb,cb,rb⟩:=steer_before p (H+1) T le_rfl prelude c (fun i=>g ((i.val+1:Nat):Int))
  have aa (j : Nat) (pos : 0<j) (cap : j≤H+1) : site blank a T j=f (j:Int) := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact ra ⟨i,by omega⟩
  have bb (j : Nat) (pos : 0<j) (cap : j≤H+1) : site blank b T j=g (j:Int) := by
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact rb ⟨i,by omega⟩
  have single (j : Nat) (pos : 0<j) : site blank a T j≠site blank b T j ↔ j=H+1 := by
    by_cases cap : j≤H+1
    · rw [aa j pos cap,bb j pos cap]
      by_cases tip : j=H+1
      · subst j
        simp [g,Incoming.flip]
      · have neq : (j:Int)≠(H:Int)+1 := by omega
        simp [g,Incoming.flip,neq,tip]
    · have out := exterior blank a b p (H+1) (fun t h=>(pa t h).trans (pb t h).symm) j (by omega)
      rw [show p+(H+1)=T from rfl] at out
      simp [out,show j≠H+1 by omega]
  have history (t : Nat) (j : Int) : evol f t j=RayEther.field t j := RayEther.history t j
  have sameClock (t : Nat) (early_ : t≤H) : evol g t 0=c t :=
    (early f H t 0 (by omega)).trans (history t 0)
  have left_ := cone f a T H (fun t _ => (ca t).trans (history t 0).symm) aa
  have right_ := cone g b T H (fun t ht => (cb t).trans (sameClock t ht).symm) bb
  have prior (t : Nat) (lt : t<H) : Mask blank a (T+t)=Mask blank b (T+t) := by
    rw [Mask,Mask,ca t,cb t,left_ t lt.le 1 (by omega),right_ t lt.le 1 (by omega)]
    exact congrArg (fun u=>c t || u) (early f H t 1 (by omega)).symm
  have white : c H=false := RayEther.white H 0 (by dsimp [H]; omega)
  have hit := Incoming.open_ray f ((H+1:Nat):Int) H (by
    intro t _
    rw [history]
    apply RayEther.white
    dsimp [H]
    omega)
  rw [show ((H+1:Nat):Int)-H=1 by omega] at hit
  refine ⟨a,b,fun t h=>⟨pa t h,pb t h⟩,fun t=>⟨ca t,cb t⟩,single,prior,
    (ca H).trans white,(cb H).trans white,?_⟩
  rw [Mask,Mask,ca H,cb H,white,left_ H le_rfl 1 (by omega),right_ H le_rfl 1 (by omega)]
  exact Ne.symm hit

/-- A new bit cannot reach site H+1 by the restart unless there have been
at least H+1 free boundary ticks after the common driver prefix. -/
theorem minimal (a b : Nat→Bool) (p T H : Nat)
    (start : ∀ t<p, a t=b t)
    (split : site blank a T (H+1)≠site blank b T (H+1)) : p+H+1≤T := by
  let r:=min p T
  by_contra! early
  have pos : T-r<H+1 := by dsimp [r]; omega
  have same := exterior blank a b r (T-r) (fun t h=>start t (h.trans_le (min_le_left ..))) (H+1) pos
  rw [show r+(T-r)=T by dsimp [r]; omega] at same
  exact split same

end Rule30Submission.MaskDelay
