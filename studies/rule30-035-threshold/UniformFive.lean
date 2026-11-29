import R034
import Ruliology.CellularAutomata.Rule30ResetFreeStrip

namespace Rule30Submission.UniformFive
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30ResetFreeRuns Rule30ResetFreeStrip
open Rule30Submission.ResetTail

/-- The phase of the leading black run is free. Choose it so its final
black site has color two and its terminating white site has color zero.
The official certificate can consequently start at site one. -/
theorem colored (f : Nat→Bool) (avoid : AvoidReset f) : ∃ r, ColoredFrom f 1 r := by
  classical
  by_cases some : ∃ z,f z=false
  · let z:=Nat.find some
    have hz : f z=false := Nat.find_spec some
    have before (q : Nat) (lt : q<z) : f q=true := by
      cases e : f q with
      | true => rfl
      | false => exact False.elim ((Nat.find_min some lt) e)
    let r (p : Nat) := if p<z then (p+3-z%3)%3 else scan f z (p-z)
    refine ⟨r,fun p hp=>?_⟩
    by_cases left : p<z
    · have prev:=before (p-1) (by omega)
      have here:=before p left
      have old : r p=(p+3-z%3)%3 := ite_eq_left left
      by_cases in_ : p+1<z
      · have nxt:=before (p+1) in_
        rw [old,show r (p+1)=(p+1+3-z%3)%3 by exact ite_eq_left in_,here,prev,nxt]
        simp; omega
      · have eql : p+1=z := by omega
        have endcol : (p+3-z%3)%3=2 := by omega
        rw [old,endcol,here,prev,eql,hz]
        simp [r,scan]
    · by_cases eq : p=z
      · subst p
        have zer : r z=0 := by simp [r,scan]
        rw [zer,hz]
        simp [r,scan]
      · have after_ := colored_after_zero f avoid z hz p (by omega)
        simpa only [r,ite_eq_right left,ite_eq_right (show ¬p+1<z by omega)] using after_
  · have ones (n : Nat) : f n=true := by
      cases eq : f n with
      | true => rfl
      | false => exact False.elim (some ⟨_,eq⟩)
    refine ⟨fun p=>p%3,?_⟩
    intro p hp
    simp [ones]
    omega

theorem strip (w : Fin 5→Nat→Bool) (law : RowRecurrence w)
    (avoid : ∀ s,AvoidReset (w s)) : ∀ p,8≤p → w 0 (p+5)=w 0 p := by
  choose colors ok using fun s=>colored (w s) (avoid s)
  exact colored_strip_five w colors 1 (by decide) ok law

private def stripAt (u : Nat→Int→Bool) (T : Nat) (cut : Int) (t : Fin 5) (p : Nat) :=
  u (T+t.val) (cut-p)

private theorem stepStrip (u : Nat→Int→Bool)
    (law : ∀ t x, u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) (T : Nat) (cut : Int) :
    RowRecurrence (stripAt u T cut) := by
  intro t p hp
  dsimp [stripAt]
  simpa only [show T+(t.val+1)=T+t.val+1 by omega,show cut-((p:Int)+1)=cut-p-1 by omega,
    show cut-((p-1:Nat):Int)=cut-p+1 by omega,rule] using law (T+t.val) (cut-p)

/-- A known spatial five-lag discrepancy forces an inverse reset within
five genuine time rows, wholly west of the site eight places to its east. -/
theorem west (u : Nat→Int→Bool)
    (law : ∀ t x,u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1)))
    (T : Nat) (y : Int) (diff : u T (y-5)≠u T y) :
    ∃ t : Fin 5, ∃ q : Int, ∃ a : Nat,
      q+(3*a+1:Nat)+1≤y+8 ∧ Reset (u (T+t.val)) q (3*a+1) := by
  let cut:=y+8
  let w:=stripAt u T cut
  have bad : ¬∀ t,AvoidReset (w t) := by
    intro no
    have repeat_:=strip w (stepStrip u law T cut) no 8 (by decide)
    apply diff
    simpa [w,stripAt,cut,show y+8-13=y-5 by omega] using repeat_
  push Not at bad
  obtain ⟨t,ht⟩:=bad
  unfold AvoidReset at ht
  push Not at ht
  obtain ⟨i,n,left,right,ones,mod⟩:=ht
  have kind : n=3*(n/3)+1 := by omega
  let q:=cut-((i+n+1:Nat):Int)
  refine ⟨t,q,n/3,?_,?_⟩
  · dsimp [q,cut]; omega
  · rw [←kind]
    refine ⟨right,?_,?_⟩
    · change u (T+t.val) (cut-i)=false at left
      rw [show q+(n:Int)+1=cut-i by dsimp [q]; omega]
      exact left
    · intro j hj
      have b:=ones (n-1-j) (by omega)
      change u (T+t.val) (cut-((i+(n-1-j)+1:Nat):Int))=true at b
      rw [show q+(j:Int)+1=cut-((i+(n-1-j)+1:Nat):Int) by dsimp [q]; omega]
      exact b

/-- A fixed fourteen-site spatial collar about the initial western
singleton edge always contains a complete reset within the next five ticks. -/
theorem edge (T : Nat) : ∃ t : Fin 5, ∃ q : Int, ∃ a : Nat,
    -(T:Int)-5≤q ∧ q+(3*a+1:Nat)+1≤ -(T:Int)+8 ∧
    Reset (cell (T+t.val)) q (3*a+1) := by
  have diff : cell T (-(T:Int)-5)≠cell T (-(T:Int)) := by
    rw [cell_eq_false_of_lt _ _ (by omega),cell_left_edge]; decide
  obtain ⟨t,q,a,high,reset⟩:=west cell (fun t x=>rfl) T (-(T:Int)) diff
  refine ⟨t,q,a,?_,high,reset⟩
  have near:=reset.2.2 0 (by omega)
  simp only [Nat.cast_zero,Int.add_zero] at near
  have tlim:=t.isLt
  by_contra! below
  rw [cell_eq_false_of_lt _ _ (by omega)] at near
  contradiction


abbrev Row := Int→Bool

def near (v : Row) (R : Nat) := v (-5)=v 0 ∨
    ∃ t : Fin 5, ∃ q : Int, ∃ a : Nat, -(R:Int)≤q ∧ q+(3*a+1:Nat)+1≤8 ∧
      Reset (evol v t.val) q (3*a+1)

private def sites (R : Nat) := Finset.Icc (-(R:Int)-5) 13

private theorem cylinder_radius (v : Row) :
    ∃ R,∀ w : Row,(∀ x∈sites R,w x=v x) → near w R := by
  by_cases eq : v (-5)=v 0
  · exact ⟨0,fun w both=>Or.inl ((both (-5) (by decide)).trans (eq.trans (both 0 (by decide)).symm))⟩
  · obtain ⟨t,q,a,high,reset⟩:=west (evol v) (fun _ _=>rfl) 0 0 (by simpa [evol] using eq)
    let R:=q.natAbs+1
    have low : -(R:Int)≤q := by
      have h:=@Int.le_natAbs (-q)
      simp only [Int.natAbs_neg] at h
      dsimp [R]; omega
    refine ⟨R,fun w same=>Or.inr ⟨t,q,a,low,by simpa using high,?_⟩⟩
    have inside (x : Int) (lo : q≤x) (hi : x≤8) : evol w t.val x=evol v t.val x := by
      have tt:=t.isLt
      apply CounterLift.light
      intro z l r
      exact same z (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨l,r,b⟩:=reset
    simp only [Nat.zero_add] at l r b
    refine ⟨(inside q (le_refl _) (by omega)).trans l,
      (inside _ (by omega) (by omega)).trans r,fun j less=>?_⟩
    exact (inside _ (by omega) (by omega)).trans (b j less)

/-- A uniform finite western margin exists, independently of the seed,
time, spatial observation point and run length. Compactness is applied to
rows; the five-tick forcing itself is the nonlinear Rule 30 strip theorem. -/
theorem finite_margin : ∃ R : Nat,∀ (v : Row),near v R := by
  classical
  choose radius works using cylinder_radius
  let cyl (v : Row) : Set Row:=⋂ i : ↥(sites (radius v)), {u | u i.val=v i.val}
  have opens (v : Row) : IsOpen (cyl v) := by
    apply isOpen_iInter_of_finite
    intro i
    change IsOpen ((fun u : Row=>u i.val) ⁻¹' {v i.val})
    exact (isOpen_discrete ({v i.val} : Set Bool)).preimage (continuous_apply i.val)
  have cover : (Set.univ : Set Row) ⊆ ⋃ v : Row,cyl v := by
    intro v _
    exact Set.mem_iUnion.mpr ⟨v,Set.mem_iInter.mpr (fun _=>rfl)⟩
  obtain ⟨seeds,sub⟩:=isCompact_univ.elim_finite_subcover cyl opens cover
  refine ⟨seeds.sup radius,fun w=>?_⟩
  obtain ⟨v,hv⟩:=Set.mem_iUnion.mp (sub (Set.mem_univ w))
  obtain ⟨hit,member⟩:=Set.mem_iUnion.mp hv
  have agreement : ∀ x∈sites (radius v),w x=v x := fun x hx =>
    Set.mem_iInter.mp member ⟨x,hx⟩
  have bound:=Finset.le_sup (f:=radius) hit
  rcases works v w agreement with eq|⟨t,q,a,lo,hi,on⟩
  · exact Or.inl eq
  · exact Or.inr ⟨t,q,a,by omega,hi,on⟩

/-- The same radius works in every translated spacetime box in every genuine
whole-line evolution. -/
theorem boxes : ∃ R : Nat,∀ (u : Nat→Int→Bool),
    (∀ t x,u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) →
    ∀ (T : Nat) (y : Int),u T (y-5)≠u T y →
      ∃ t : Fin 5, ∃ q : Int, ∃ a : Nat, y-R≤q ∧ q+(3*a+1:Nat)+1≤y+8 ∧
        Reset (u (T+t.val)) q (3*a+1) := by
  obtain ⟨R,uniform⟩:=finite_margin
  refine ⟨R,fun u law T y diff=>?_⟩
  let v (x : Int):=u T (y+x)
  have shift (n : Nat) (x : Int) : evol v n x=u (T+n) (y+x) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [evol,ih,ih,ih,show T+(n+1)=(T+n)+1 by omega,law,
        show y+(x-1)=y+x-1 by omega,show y+(x+1)=y+x+1 by omega]
  rcases uniform v with eq|⟨t,q,a,lo,hi,reset⟩
  · exact False.elim (diff (by simpa [v,sub_eq_add_neg] using eq))
  · refine ⟨t,y+q,a,by omega,by omega,?_⟩
    obtain ⟨l,r,b⟩:=reset
    simp only [shift] at l r b
    exact ⟨l,by simpa only [Int.add_assoc] using r,fun j hj=>by simpa only [Int.add_assoc] using b j hj⟩


private def ring (v : Fin 5→Bool) : Nat → Fin 5→Bool
  | 0 => v
  | t+1 => fun i=>rule (ring v t (i+4)) (ring v t i) (ring v t (i+1))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem five_clock : ∀ v : Fin 5→Bool,ring v 10 0=ring v 5 0 := by decide +kernel

private def phase (x : Int) : Fin 5 := ⟨(x%5).toNat,by omega⟩

private theorem ring_evol (v : Fin 5→Bool) (t : Nat) (x : Int) :
    evol (fun y=>v (phase y)) t x=ring v t (phase x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have l : phase (x-1)=phase x+4 := by apply Fin.ext; change ((x-1)%5).toNat=(((x%5).toNat)+4)%5; omega
    have r : phase (x+1)=phase x+1 := by apply Fin.ext; change ((x+1)%5).toNat=(((x%5).toNat)+1)%5; omega
    rw [evol,ih,ih,ih,l,r,ring]

private theorem five_local (v : Row)
    (agree : ∀ x : Int,-5≤x → x≤10 → v (x-5)=v x) : evol v 10 0=evol v 5 0 := by
  let w (i : Fin 5):=v i.val
  have same (x : Int) (lo : -10≤x) (hi : x≤10) : v x=w (phase x) := by
    change v x=v (↑(x%5).toNat:Int)
    rw [Int.toNat_of_nonneg (by omega : 0≤x%5)]
    by_cases farleft : x < -5
    · have a:=agree (x+5) (by omega) (by omega)
      have b:=agree (x+10) (by omega) (by omega)
      rw [show x+5-5=x by omega] at a
      rw [show x+10-5=x+5 by omega] at b
      rw [show x%5=x+10 by omega]
      exact a.trans b
    by_cases left : x<0
    · have a:=agree (x+5) (by omega) (by omega)
      simpa only [show x+5-5=x by omega,show x%5=x+5 by omega] using a
    by_cases small : x<5
    · rw [show x%5=x by omega]
    by_cases less : x<10
    · rw [show x%5=x-5 by omega]; exact (agree x (by omega) hi).symm
    · have e : x=10 := by omega
      subst x
      exact (agree 10 (by decide) (by decide)).symm.trans (agree 5 (by decide) (by decide)).symm
  have at_ (t : Nat) (h : t≤10) : evol v t 0=ring w t 0 := by
    exact (CounterLift.light v _ t 0 (fun x lo hi=>same x (by omega) (by omega))).trans (ring_evol w t 0)
  rw [at_ 10 (by decide),at_ 5 (by decide),five_clock]

/-- A five-lag temporal mismatch forces a reset near the stationary observer.
The strip is uniform in the time, whole-line configuration and its period. -/
theorem center_boxes : ∃ W : Nat,∀ (u : Nat→Int→Bool),
    (∀ t x,u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) →
    ∀ T : Nat,u (T+10) 0≠u (T+5) 0 → ∃ t : Fin 5, ∃ q : Int, ∃ a : Nat,
      -(W:Int)≤q ∧ q+(3*a+1:Nat)+1≤18 ∧ Reset (u (T+t.val)) q (3*a+1) := by
  obtain ⟨R,uniform⟩:=boxes
  refine ⟨R+5,fun u law T ne=>?_⟩
  have re (n : Nat) (x : Int) : evol (u T) n x = u (T+n) x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [evol,ih,ih,ih,show T+(n+1)=(T+n)+1 by omega,law]
  have gap : ¬∀ x : Int,-5≤x → x≤10 → u T (x-5)=u T x := by
    intro agree
    have equal:=five_local (u T) agree
    rw [re,re] at equal
    exact ne equal
  push Not at gap
  obtain ⟨x,lo,hi,dx⟩:=gap
  obtain ⟨t,q,a,l,r,reset⟩:=uniform u law T x dx
  exact ⟨t,q,a,by omega,by omega,reset⟩

/-- Every proposed center word with a genuine five-lag disagreement forces
a complete reset in the same bounded strip once per translated five-tick
window. A multiple of five can still have a five-lag disagreement. -/
theorem periodic_boxes : ∃ W : Nat,∀ (u : Nat→Int→Bool),
    (∀ t x,u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) →
    ∀ (N P S : Nat),N≤S+5 → (∀ t≥N,u (t+P) 0=u t 0) → u (S+10) 0≠u (S+5) 0 →
    ∀ m : Nat,∃ t : Fin 5, ∃ q : Int, ∃ a : Nat,
      -(W:Int)≤q ∧ q+(3*a+1:Nat)+1≤18 ∧ Reset (u (S+m*P+t.val)) q (3*a+1) := by
  obtain ⟨W,h⟩:=center_boxes
  refine ⟨W,fun u law N P S late per ne m=>h u law (S+m*P) ?_⟩
  have rep:=Rule30Jen.periodic_mul (f:=fun t=>u t 0) per
  rw [show S+m*P+10=(S+10)+m*P by omega,show S+m*P+5=(S+5)+m*P by omega,
    rep m (S+10) (by omega),rep m (S+5) late]
  exact ne

end Rule30Submission.UniformFive
