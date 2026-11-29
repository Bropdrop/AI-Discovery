import PhaseExclusion

namespace Rule30Submission.MultiReset
open Rule30Submission ResetTail

/-- A white-black-white reset pins any one western predecessor bit, using
    only upper-row agreement in the intervening finite interval. -/
theorem pinned (f g : Int→Bool) (x p : Int) (west : x<p)
    (same : ∀ y,x<y → y≤p+2 → step f y=step g y)
    (word : Reset (step f) p 1) : f x=g x := by
  let d:=(p-x-1).toNat
  let w (j : Nat):=step f (x+j+1)
  have coord : x+(d:Int)+1=p := by dsimp [d]; omega
  have rg : Reset (step g) p 1 := by
    obtain ⟨l,r,o⟩:=word
    refine ⟨(same _ (by omega) (by omega)).symm.trans l,
      (same _ (by omega) (by omega)).symm.trans r,?_⟩
    intro j less
    exact (same _ (by omega) (by omega)).symm.trans (o j less)
  have decodeF:=PhaseExclusion.recover f 0 x w d 0 (fun _ _=>rfl) (coord ▸ word)
  have decodeG:=PhaseExclusion.recover g 0 x w d 0 (fun j less=>
    same _ (by omega) (by omega)) (coord ▸ rg)
  exact decodeF.symm.trans decodeG

def checker (phase x : Int) := decide ((x+phase)%2=0)

private theorem fixed (phase x : Int) : step (checker phase) x=checker phase x := by
  unfold step checker Ruliology.CellularAutomata.Rule30Jen.rule
  by_cases on : (x+phase)%2=0
  · simp [on,show (x-1+phase)%2≠0 by omega,show (x+1+phase)%2≠0 by omega]
  · simp [on,show (x-1+phase)%2=0 by omega,show (x+1+phase)%2=0 by omega]

private theorem layer (f g : Int→Bool) (a s b phase : Int) (width : s+3≤b)
    (same : ∀ x,a≤x → x≤b → step f x=step g x)
    (mark : ∀ x,s≤x → x≤b → step f x=checker phase x) :
    (∀ x,a-1≤x → x≤b-4 → f x=g x) ∧
    (∀ x,s-1≤x → x≤b-4 → f x=checker phase x) := by
  let p:=if (b-2+phase)%2=1 then b-2 else b-3
  have lo : b-3≤p := by dsimp [p]; split <;> omega
  have hi : p≤b-2 := by dsimp [p]; split <;> omega
  have wp : (p+phase)%2=1 := by dsimp [p]; split <;> omega
  have word : Reset (step f) p 1 := by
    constructor
    · rw [mark p (by omega) (by omega)]
      simp [checker,show (p+phase)%2≠0 by omega]
    constructor
    · rw [mark _ (by omega) (by omega)]
      simp [checker,show (p+1+1+phase)%2≠0 by omega]
    · intro j small
      have z : j=0 := by omega
      subst j
      rw [mark _ (by omega) (by omega)]
      simp [checker,show (p+1+phase)%2=0 by omega]
  constructor
  · intro x low high
    exact pinned f g x p (by omega) (fun y west near=>same y (by omega) (by omega)) word
  · intro x low high
    exact pinned f (checker phase) x p (by omega)
      (fun y west near=>(mark y (by omega) (by omega)).trans (fixed phase y).symm) word

/-- An alternating terminal suffix of length 3h+1 or more synchronizes
    predecessor histories on an explicit moving interval for h ticks.
    All terminal bits west of the suffix may vary freely, subject only
    to equality between the two histories. -/
theorem ancestors (u v : Nat→Int→Bool)
    (du : ∀ t x,u (t+1) x=step (u t) x) (dv : ∀ t x,v (t+1) x=step (v t) x)
    (h : Nat) (a s b phase : Int) (margin : s+3*(h:Int)≤b)
    (ag : ∀ x,a≤x → x≤b → u h x=v h x)
    (mark : ∀ x,s≤x → x≤b → u h x=checker phase x) :
    ∀ j≤h,∀ x,a-(j:Int)≤x → x≤b-4*(j:Int) → u (h-j) x=v (h-j) x := by
  have both (j : Nat) (age : j≤h) :
      (∀ x,a-(j:Int)≤x → x≤b-4*(j:Int) → u (h-j) x=v (h-j) x) ∧
      (∀ x,s-(j:Int)≤x → x≤b-4*(j:Int) → u (h-j) x=checker phase x) := by
    induction j with
    | zero => simpa using And.intro ag mark
    | succ j ih =>
      obtain ⟨common,tape⟩:=ih (by omega)
      let t:=h-(j+1)
      have tick : t+1=h-j := by dsimp [t]; omega
      obtain ⟨old,sub⟩:=layer (u t) (v t) (a-j) (s-j) (b-4*(j:Int)) phase (by omega)
        (fun x l r=>by rw [←du,←dv,tick]; exact common x l r)
        (fun x l r=>by rw [←du,tick]; exact tape x l r)
      exact ⟨fun x l r=>old x (by omega) (by omega),fun x l r=>sub x (by omega) (by omega)⟩
  exact fun j hj=>(both j hj).1

/-- The length-5h checkerboard alone resets the complete 2h-bit state of
    the right-to-left inverse transducer for h Rule 30 steps. The location
    of the forced state is the left edge of the marker minus h. -/
theorem full_memory (u : Nat→Int→Bool) (du : ∀ t x,u (t+1) x=step (u t) x)
    (h : Nat) (positive : 0<h) (a phase : Int)
    (word : ∀ x,a≤x → x<a+5*(h:Int) → u h x=checker phase x) :
    ∀ j : Nat,j<2*h → u 0 (a-h+j)=checker phase (a-h+j) := by
  have tape (x : Int) (l : a≤x) (r : x≤a+5*(h:Int)-1) := word x l (by omega)
  have sync:=ancestors u (fun _ x=>checker phase x) du (fun _ x=>(fixed phase x).symm)
    h a a (a+5*(h:Int)-1) phase (by omega) tape tape h (by omega)
  intro j small
  simpa only [Nat.sub_self] using sync (a-h+j) (by omega) (by omega)

end Rule30Submission.MultiReset
