import R037

namespace Rule30Submission.BlackPulse
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- First hitting time of the absorbing eastern pair 01 when the current pair is 00.
The arguments are eastern sites 3 through 6. -/
def fromVoid (c d e f : Bool) : Nat :=
  if c then (if d && (e || f) then 8 else 4) else (if d then 6 else 2)

/-- The exact number of black driver ticks until the first two eastern cells read 01.
The seven arguments are the eastern cells in increasing order. -/
def latency (a b c d e f g : Bool) : Nat :=
  if a then
    if b || c then 1 + fromVoid (rule b c d) (rule c d e) (rule d e f) (rule e f g) else 1
  else if b then 0 else fromVoid c d e f

private theorem one :
    ∀ a b c d e f g h : Bool,
      latency (rule true a b) (rule a b c) (rule b c d) (rule c d e)
        (rule d e f) (rule e f g) (rule f g h) = latency a b c d e f g - 1 := by decide

def radius (x : Int→Bool) (t : Nat) (p : Int) : Nat :=
  latency (evol x t (p+1)) (evol x t (p+2)) (evol x t (p+3)) (evol x t (p+4))
    (evol x t (p+5)) (evol x t (p+6)) (evol x t (p+7))

private theorem step (x : Int→Bool) (t : Nat) (p : Int) (black : evol x t p=true) :
    radius x (t+1) p=radius x t p-1 := by
  unfold radius
  simp only [evol]
  convert one (evol x t (p+1)) (evol x t (p+2)) (evol x t (p+3)) (evol x t (p+4))
    (evol x t (p+5)) (evol x t (p+6)) (evol x t (p+7)) (evol x t (p+8)) using 1
  grind

/-- An arbitrarily long segment of the actual evolution with a black driver acts
as truncated subtraction on the seven-cell state. -/
theorem countdown (x : Int→Bool) (a : Nat) (p : Int) (m : Nat)
    (black : ∀ i<m,evol x (a+i) p=true) :
    radius x (a+m) p=radius x a p-m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a+(m+1)=a+m+1 by omega,step _ _ _ (black m (by omega)),
      ih (fun i hi=>black i (by omega))]; omega

theorem bounded (x : Int→Bool) (a : Nat) (p : Int) : radius x a p≤9 := by
  apply (show ∀ a b c d e f g : Bool,latency a b c d e f g≤9 by decide)

theorem captured (x : Int→Bool) (a : Nat) (p : Int) :
    radius x a p=0 ↔ evol x a (p+1)=false ∧ evol x a (p+2)=true := by
  apply (show ∀ a b c d e f g : Bool,latency a b c d e f g=0 ↔ a=false ∧ b=true by decide)

def clip (a b c d : Bool) : Nat :=
  if a then 1 else if b then 2 else if c then 3 else if d then 4 else 5

def decode (r : Nat) : Nat :=
  if r%2=1 then 1 else if r=0 then 2 else if r=6 then 4 else if r=2 then 5 else 3

/-- Decode the first occupied eastern site through depth four. Five means all
four sites are white; it does not assert that site five is occupied. -/
theorem decode_row (x : Int→Bool) (a : Nat) (p : Int) :
    clip (evol x a (p+1)) (evol x a (p+2)) (evol x a (p+3)) (evol x a (p+4))=
      decode (radius x a p) := by
  apply (show ∀ a b c d e f g : Bool,clip a b c d=decode (latency a b c d e f g) by decide)

private theorem clip_positions (f : Nat→Bool) (n : Nat) (cap : n≤4) :
    (∃ j : Nat,1≤j ∧ j≤n ∧ f j=true) ↔ clip (f 1) (f 2) (f 3) (f 4)≤n := by
  constructor
  · rintro ⟨j,lo,hi,lit⟩
    have room : j≤4:=by omega
    interval_cases j <;> simp_all [clip] <;> split_ifs <;> omega
  · intro h
    by_cases a : f 1=true
    · exact ⟨1,by omega,by simpa [clip,a] using h,a⟩
    by_cases b : f 2=true
    · exact ⟨2,by omega,by simpa [clip,a,b] using h,b⟩
    by_cases c : f 3=true
    · exact ⟨3,by omega,by simpa [clip,a,b,c] using h,c⟩
    by_cases d : f 4=true
    · exact ⟨4,by omega,by simpa [clip,a,b,c,d] using h,d⟩
    simp [clip,a,b,c,d] at h
    omega

private theorem all_positions (f : Nat→Bool) (n : Nat)
    (useful : clip (f 1) (f 2) (f 3) (f 4)≤4 ∨ n≤4) :
    (∃ j : Nat,1≤j ∧ j≤n ∧ f j=true) ↔ clip (f 1) (f 2) (f 3) (f 4)≤n := by
  by_cases cap : n≤4
  · exact clip_positions _ _ cap
  have hit:=(clip_positions f 4 le_rfl).mpr (useful.resolve_right cap)
  exact iff_of_true (by rcases hit with ⟨j,hj,small,on⟩;exact ⟨j,hj,by omega,on⟩)
    (by have := useful.resolve_right cap;omega)

/-- If two visits have the same incoming latency and the same
black/white driver, their white-run outputs can split only after the first four
white observations, and only if both outgoing residuals equal two. -/
theorem fork_exception (x : Int→Bool) (a b : Nat) (p : Int) (m h : Nat)
    (blackA : ∀ i<m,evol x (a+i) p=true) (blackB : ∀ i<m,evol x (b+i) p=true)
    (whiteA : ∀ i<h,evol x (a+m+i) p=false) (whiteB : ∀ i<h,evol x (b+m+i) p=false)
    (same : radius x a p=radius x b p)
    (fork : evol x (a+m+h) (p+1) ≠ evol x (b+m+h) (p+1)) :
    4≤h ∧ m≤7 ∧ radius x a p=m+2 := by
  let ra:=radius x a p-m
  let fa:Nat→Bool:=fun j=>evol x (a+m) (p+j)
  let fb:Nat→Bool:=fun j=>evol x (b+m) (p+j)
  have ca : clip (fa 1) (fa 2) (fa 3) (fa 4)=decode ra :=
    (decode_row x (a+m) p).trans (congrArg decode (countdown x a p m blackA))
  have cb : clip (fb 1) (fb 2) (fb 3) (fb 4)=decode ra := by
    exact (decode_row x (b+m) p).trans (congrArg decode ((countdown x b p m blackB).trans
      (congrArg (fun z=>z-m) same.symm)))
  have excluded (room : decode ra≤4 ∨ h+1≤4) : False := by
    have ea:=(Arrival.white_read x (a+m) p h whiteA).trans
      (all_positions fa (h+1) (by rwa [ca]))
    have eb:=(Arrival.white_read x (b+m) p h whiteB).trans
      (all_positions fb (h+1) (by rwa [cb]))
    rw [ca] at ea
    rw [cb] at eb
    apply fork
    exact Bool.eq_iff_iff.mpr (ea.trans eb.symm)
  have late : 4≤h:=by by_contra! z;exact excluded (Or.inr (by omega))
  have duty : ra=2:=by
    by_contra ne
    apply excluded
    left
    unfold decode
    split_ifs <;> omega
  have boundedA:=bounded x a p
  dsimp [ra] at duty
  exact ⟨late,by omega,by omega⟩

/-- Two finite solid seeds sharing their left endpoint. They start with the same
latency three. One black tick leaves the exceptional residual two in both.
The fifth white-phase observations (offset four) differ, while their centers
are simultaneously white at those observations and at all earlier white ticks. -/
theorem finite_exception :
    let f : Int→Bool:=fun j=>decide (-7≤j ∧ j≤4)
    let g : Int→Bool:=fun j=>decide (-7≤j ∧ j≤5)
    evol f 0 0=true ∧ evol g 0 0=true ∧ radius f 0 0=3 ∧ radius g 0 0=3 ∧
    (∀ i : Fin 5,evol f (1+i.val) 0=false ∧ evol g (1+i.val) 0=false) ∧
    (∀ i : Fin 4,evol f (1+i.val) 1=evol g (1+i.val) 1) ∧
    evol f 5 1=true ∧ evol g 5 1=false := by decide

end Rule30Submission.BlackPulse
