import MovingEdge

namespace Rule30Submission.SeedInvariant
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision

/-- The endpoints are occupied, and the row vanishes strictly outside them. -/
def Hull (v : Row) (l r : Int) :=
  v l=true ∧ v r=true ∧ ∀ x,x<l ∨ r<x → v x=false

private theorem ordered {v : Row} {l r : Int} (f : Hull v l r) : l≤r := by
  by_contra! rev
  have eq:=f.2.2 l (Or.inr rev)
  rw [f.1] at eq
  contradiction

private theorem exact_hull {v : Row} {l r a b : Int} (h : Hull v l r) (g : Hull v a b) :
    l=a ∧ r=b := by
  have inside (x : Int) (on : v x=true) (a b : Int) (f : Hull v a b) : a≤x ∧ x≤b := by
    constructor
    · by_contra! lt
      have no:=f.2.2 x (Or.inl lt)
      rw [on] at no; contradiction
    · by_contra! lt
      have no:=f.2.2 x (Or.inr lt)
      rw [on] at no; contradiction
  obtain ⟨a₁,_⟩:=inside _ h.1 _ _ g
  obtain ⟨_,b₁⟩:=inside _ h.2.1 _ _ g
  obtain ⟨a₂,_⟩:=inside _ g.1 _ _ h
  obtain ⟨_,b₂⟩:=inside _ g.2.1 _ _ h
  omega

/-- Both endpoints of every occupied finite row expand one site per tick. -/
theorem edges (v : Row) (l r : Int) (f : Hull v l r) (h : Nat) :
    Hull (evol v h) (l-h) (r+h) := by
  induction h with
  | zero => simpa [evol] using f
  | succ h ih =>
    have west (x : Int) (bound : x<l-h) : evol v h x=false := ih.2.2 x (Or.inl bound)
    have east (x : Int) (bound : r+h<x) : evol v h x=false := ih.2.2 x (Or.inr bound)
    refine ⟨?_,?_,?_⟩
    · simp only [evol,west _ (by omega : l-((h+1:Nat):Int)-1<l-h),
        west _ (by omega : l-((h+1:Nat):Int)<l-h),
        show l-((h+1:Nat):Int)+1=l-h by omega,ih.1]; rfl
    · simp only [evol,east _ (by omega : r+h<r+((h+1:Nat):Int)),
        east _ (by omega : r+h<r+((h+1:Nat):Int)+1),
        show r+((h+1:Nat):Int)-1=r+h by omega,ih.2.1]; rfl
    · intro x off
      rcases off with lt|gt
      · simp only [evol,west (x-1) (by omega),west x (by omega),west (x+1) (by omega)]; rfl
      · simp only [evol,east (x-1) (by omega),east x (by omega),east (x+1) (by omega)]; rfl

private theorem solo (s : Nat) (y : Int) : Hull (fun x=>cell s (x-y)) (y-s) (y+s) := by
  have h : Hull (one y) y y := by
    refine ⟨by simp [one],by simp [one],fun z off=>?_⟩
    simp only [one,decide_eq_false (by omega : z≠y)]
  have g:=edges _ _ _ h s
  simpa only [show evol (one y) s=(fun x=>cell s (x-y)) by funext x; exact translate ..] using g

private theorem align {v : Row} {l r : Int} (f : Hull v l r) {h s : Nat} {y : Int}
    (eq : ∀ x,evol v h x=cell s (x-y)) : l-h=y-s ∧ r+h=y+s := by
  have future:=edges v l r f h
  rw [show evol v h=(fun x=>cell s (x-y)) by funext x; exact eq x] at future
  exact exact_hull future (solo s y)

/-- Every future row of an odd-diameter finite seed differs from every
translated singleton row, regardless of either observation age. -/
theorem odd_span (v : Row) (l r : Int) (f : Hull v l r) (odd : (r-l)%2=1) :
    ¬ ∃ (h s : Nat) (y : Int),∀ x,evol v h x=cell s (x-y) := by
  rintro ⟨h,s,y,eq⟩
  obtain ⟨left_,right_⟩:=align f eq
  omega

/-- The rightmost discrepancy of two right-tail-agreeing configurations
has constant depth from any edge moving east at speed one. -/
theorem last_difference (u v : Row) (r : Int) (same : ∀ x,r<x → u x=v x)
    (split : ∃ x,u x≠v x) :
    ∃ q : Int,q≤r ∧ ∀ h : Nat,
      evol u h (q+h)≠evol v h (q+h) ∧ ∀ x,q+h<x → evol u h x=evol v h x := by
  have cap (z : Int) (bad : u z≠v z) : z≤r := by
    by_contra! gt
    exact bad (same z gt)
  obtain ⟨q,diff,high⟩:=Int.exists_greatest_of_bdd ⟨r,cap⟩ split
  have clear (x : Int) (after_ : q<x) : u x=v x := by
    by_contra bad
    exact (not_le_of_gt after_) (high x bad)
  refine ⟨q,cap _ diff,fun h=>⟨?_,?_⟩⟩
  · exact CounterLift.tip_flip u v h (q+h) (fun x lo hi=>clear x (by omega))
      (by simpa only [show q+(h:Int)-h=q by omega] using diff)
  · exact fun x gt=>CounterLift.light u v h x (fun z lo hi=>clear z (by omega))

private theorem run_solo (s h : Nat) (y x : Int) :
    evol (fun z=>cell s (z-y)) h x=cell (s+h) (x-y) := by
  have restart:=CounterLift.shift (one y) s h x
  rw [translate,show evol (one y) s=(fun z=>cell s (z-y)) by funext z; exact translate ..] at restart
  exact restart.symm

/-- Membership in a translated singleton orbit cannot first arise after a
positive number of ticks. The reverse implication uses right-tail injectivity
and the exact finite endpoints to exclude a negative ancestral age. -/
theorem orbit_test (v : Row) (l r : Int) (f : Hull v l r) (h s : Nat) (y : Int) :
    (∀ x,evol v h x=cell s (x-y)) ↔ h≤s ∧ ∀ x,v x=cell (s-h) (x-y) := by
  constructor
  · intro eq
    obtain ⟨left_,right_⟩:=align f eq
    have order:=ordered f
    have time : h≤s := by omega
    refine ⟨time,?_⟩
    by_contra! unequal
    let old : Row:=fun x=>cell (s-h) (x-y)
    have past:=solo (s-h) y
    obtain ⟨q,_,bad⟩:=last_difference v old r (fun x gt=>
      (f.2.2 x (Or.inr gt)).trans (past.2.2 x (Or.inr (by omega))).symm) unequal
    apply (bad h).1
    rw [eq,show evol old h (q+h)=cell ((s-h)+h) ((q+h)-y) by exact run_solo ..,
      Nat.sub_add_cancel time]
  · rintro ⟨time,old⟩ x
    rw [show v=(fun z=>cell (s-h) (z-y)) by funext z; exact old z,run_solo,Nat.sub_add_cancel time]

def Outside (v : Row) := ¬ ∃ (h s : Nat) (y : Int),∀ x,evol v h x=cell s (x-y)

/-- Both moving-edge witness seeds stay outside every translated singleton
orbit at every age. Their occupied diameters are respectively one and three. -/
theorem moving (L : Int) (b : Bool) : Outside (MovingEdge.start L b) := by
  let r:=if b then L+3 else L+1
  have hull : Hull (MovingEdge.start L b) L r:=MovingEdge.support L b
  exact odd_span _ _ _ hull (by cases b <;> dsimp [r] <;> omega)

/-- Even-diameter control. The row 101 has the same hull as the singleton
at age one but misses its center. No later row can repair that discrepancy. -/
theorem even_span_control : Outside (two 0 2) := by
  let v:=two 0 2
  have hull : Hull v 0 2 := by
    refine ⟨by decide,by decide,fun x outside=>?_⟩
    simp [v,two,one,show x≠0 by omega,show x≠2 by omega]
  rintro ⟨h,s,y,eq⟩
  obtain ⟨west,east⟩:=align hull eq
  obtain ⟨_,old⟩:=(orbit_test _ _ _ hull _ _ _).mp eq
  have mid:=old 1
  rw [show s-h=1 by omega,show (1:Int)-y=0 by omega] at mid
  exact (by decide : two 0 2 1≠cell 1 0) mid

/-- Add two remote black sites and truncate beyond them. On a prescribed
finite spacetime box the new evolution exactly shadows the original, while
its odd occupied diameter rules out singleton ancestry for every future row. -/
theorem shadow (v : Row) (H W : Nat) :
    ∃ w : Row,CounterLift.Bounded w ∧ Outside w ∧
      ∀ h≤H,∀ x : Int,-(W:Int)≤x → x≤W → evol w h x=evol v h x := by
  let m : Int:=H+W+1
  let w : Row:=fun x=>if x= -m ∨ x=m+1 then true else if -m<x ∧ x<m+1 then v x else false
  have hull : Hull w (-m) (m+1) := by
    refine ⟨by simp [w],by simp [w],fun x outside=>?_⟩
    have pos : 0<m := by dsimp [m]; omega
    simp only [w,ite_eq_right (show ¬(x= -m ∨ x=m+1) by omega),ite_eq_right (show ¬(-m<x ∧ x<m+1) by omega)]
  refine ⟨w,⟨H+W+2,fun x out=>hull.2.2 x (by dsimp [m]; omega)⟩,
    odd_span w _ _ hull (by omega),?_⟩
  intro h age x lo hi
  apply CounterLift.light
  intro z low high
  have inside : -m<z ∧ z<m+1 := by dsimp [m]; omega
  simp only [w,ite_eq_right (show ¬(z= -m ∨ z=m+1) by omega),ite_eq_left inside]

/-- The pair for every finite prescribed clock can be realized with BOTH
seeds permanently outside the translated singleton orbit. -/
theorem arbitrary_clock (P : Nat) (pos : 0<P) (clock : Nat→Bool) :
    let h:=2*P-1
    ∃ a b : Row, CounterLift.Bounded a ∧ CounterLift.Bounded b ∧ Outside a ∧ Outside b ∧
      (∀ t≤h,evol a t 0=clock t ∧ evol b t 0=clock t) ∧
      (FiniteHorizon.eastWord (4*P) h a,FiniteHorizon.eastWord (4*P) h b)∈PairTree.candidates P := by
  let h:=2*P-1
  obtain ⟨u,v,_,_,_,cl,pair⟩:=FiniteHorizon.admissible P pos clock
  obtain ⟨a,ba,oa,copyA⟩:=shadow u h (4*P)
  obtain ⟨b,bb,ob,copyB⟩:=shadow v h (4*P)
  refine ⟨a,b,ba,bb,oa,ob,fun t age=>⟨(copyA t age 0 (by omega) (by omega)).trans (cl t age).1,
    (copyB t age 0 (by omega) (by omega)).trans (cl t age).2⟩,?_⟩
  have copy (w z : Row) (eq : ∀ x : Int,-((4*P:Nat):Int)≤x → x≤(4*P:Nat) →
        evol w h x=evol z h x) : FiniteHorizon.eastWord (4*P) h w=FiniteHorizon.eastWord (4*P) h z := by
    funext i
    exact eq _ (by omega) (by have := i.isLt; omega)
  rwa [copy a u (copyA h le_rfl),copy b v (copyB h le_rfl)]

end Rule30Submission.SeedInvariant
