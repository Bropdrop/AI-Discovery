import EtherAge

namespace Rule30Submission.ForkCorridor
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen
open Rule30Submission.ResetTail

/-- A chain of inverse resets in the later *singleton* history prevents a
joint observer match as soon as the pulled-back interval includes its western
edge. The early and late rows may be arbitrarily far apart in time. -/
theorem excludes {a b h k : Nat} (ordered : a<b) (old : k≤a)
    (r : Nat→Int) (start : r 0=0)
    (markers : ∀ j<k, ∃ p : Int, r (j+1)<p ∧ p+2≤r j ∧ Reset (cell (b-j)) p 1)
    (left_reach : b≤h+2*k) (right_reach : (k:Int)-b≤r k) :
    (∃ s≤h,cell (a+s) 0≠cell (b+s) 0) ∨
      ∃ s<h,orCol 0 (a+s)≠orCol 0 (b+s) := by
  by_contra! agree
  have row (x : Int) (lo : -(h:Int)≤x) (hi : x≤r 0) : cell a x=cell b x := by
    rw [start] at hi
    have eq := (determine (i:=0) h agree.1 agree.2 (-x).toNat 0 (by omega)).1
    simpa only [Nat.add_zero,show (0:Int)-((-x).toNat:Int)=x by omega] using eq
  have equal := EtherAge.reset_cone_two cell cell (fun _ _=>rfl) (fun _ _=>rfl)
    a b k (-(h:Int)) r old (by omega) markers row ((k:Int)-b) (by omega) right_reach
  rw [cell_eq_false_of_lt _ _ (by omega),show (k:Int)-b= -((b-k:Nat):Int) by omega,
    cell_left_edge] at equal
  contradiction

/-- One reset forces a black parent immediately to its west. Therefore the
eastmost zero of a reset on the preceding row cannot occupy that parent. This
costs an extra site even for shortest markers. -/
private theorem separation (f : Int→Bool) {p q : Int} {m n : Nat}
    (upper : Reset (step f) p (3*m+1)) (lower : Reset f q (3*n+1))
    (left_of : q+(3*n+1:Nat)+1<p) : q+(3*n+1:Nat)+1≤p-2 := by
  have on := black f p m upper
  have off := lower.2.1
  by_contra! near
  rw [show q+(3*n+1:Nat)+1=p-1 by omega,on] at off
  contradiction

/-- Universal speed limit for this inverse procedure. All lengths 3m+1
of black runs in its synchronizing words are allowed. No singleton or center
period is assumed. After k>0 steps the right endpoint loses at least 4k−1. -/
theorem minimum_loss (u : Nat→Int→Bool) (law : ∀ t x,u (t+1) x=step (u t) x)
    {b k : Nat} (nonempty : 0<k) (age : k≤b) (r : Nat→Int)
    (markers : ∀ j<k, ∃ p : Int, ∃ m : Nat,
      r (j+1)<p ∧ p+(3*m+1:Nat)+1≤r j ∧ Reset (u (b-j)) p (3*m+1)) :
    r k ≤ r 0-4*(k:Int)+1 := by
  have advance (j : Nat) (hj : j<k) (p : Int) (m : Nat)
      (east : p+(3*m+1:Nat)+1≤r j) (marker : Reset (u (b-j)) p (3*m+1)) :
      p ≤ r 0-2-4*(j:Int) := by
    induction j generalizing p m with
    | zero => omega
    | succ j ih =>
      obtain ⟨q,n,west,hi,prev⟩ := markers j (by omega)
      have above := ih (by omega) q n hi prev
      have t : b-j=(b-(j+1))+1 := by omega
      have ruleEq : u (b-j)=step (u (b-(j+1))) := funext fun x=>by rw [t]; exact law _ _
      rw [ruleEq] at prev
      have sep := separation _ prev marker (lt_of_le_of_lt east west)
      omega
  obtain ⟨p,m,west,east,marker⟩ := markers (k-1) (by omega)
  have bound := advance (k-1) (by omega) p m east marker
  rw [show k-1+1=k by omega] at west
  omega

/-- Independently of how many resets exist, this method can reach the western
edge at the later age b only if the observed depth is at least (3b−2)/5. -/
theorem necessary_depth (u : Nat→Int→Bool) (law : ∀ t x,u (t+1) x=step (u t) x)
    {b k h : Nat} (age : k≤b) (r : Nat→Int) (start : r 0≤0)
    (markers : ∀ j<k, ∃ p : Int, ∃ m : Nat,
      r (j+1)<p ∧ p+(3*m+1:Nat)+1≤r j ∧ Reset (u (b-j)) p (3*m+1))
    (left_reach : b≤h+2*k) (right_reach : (k:Int)-b≤r k) : 3*b≤5*h+2 := by
  by_cases z : k=0
  · omega
  have loss := minimum_loss u law (by omega) age r markers
  omega

private def stripes (_ : Nat) (x : Int) : Bool := decide (x%2=1)

private theorem stripeLaw (t : Nat) (x : Int) : stripes (t+1) x=step (stripes t) x := by
  unfold stripes step rule
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
  · simp [h,show (x-1)%2=1 by omega,show (x+1)%2=1 by omega]
  · simp [h,show (x-1)%2=0 by omega,show (x+1)%2=0 by omega]

/-- Sharpness for the marker speed on unrestricted genuine Rule 30 histories.
Alternating fixed stripes realize the minimal cumulative loss at every depth. -/
theorem sharp (k : Nat) (pos : 0<k) :
    ∃ (u : Nat→Int→Bool) (r : Nat→Int),
      (∀ t x,u (t+1) x=step (u t) x) ∧ r 0=0 ∧ r k=1-4*(k:Int) ∧
      ∀ j<k,∃ p : Int,r (j+1)<p ∧ p+2≤r j ∧ Reset (u (k-j)) p 1 := by
  let r (j : Nat) : Int := if j=0 then 0 else 1-4*(j:Int)
  refine ⟨stripes,r,stripeLaw,by rfl,by simp [r,Nat.ne_of_gt pos],?_⟩
  intro j _
  let p := -2-4*(j:Int)
  refine ⟨p,?_,?_,?_,?_,?_⟩
  · simp only [r,Nat.succ_ne_zero,ite_false,Nat.cast_add,Nat.cast_one,p]; omega
  · dsimp [r,p]; split <;> omega
  · simp [stripes,show p%2=0 by dsimp [p]; omega]
  · change decide ((p+1+1)%2=1)=false
    rw [show (p+1+1)%2=0 by dsimp [p]; omega]; decide
  · intro i hi
    simp [stripes,show (p+(i:Int)+1)%2=1 by dsimp [p]; omega]

end Rule30Submission.ForkCorridor
