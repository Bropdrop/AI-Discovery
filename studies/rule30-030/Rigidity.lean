import R029

namespace Rule30Submission.Rigidity
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30Submission.SourceMemory

/-- Weighted use of two successive genuine bond snapshots at one starting site. -/
def localRead (t : Nat) (x : Int) : Bool :=
  xor (Q t (x-1)) ((!cell t x) &&
    xor (cell t (x+1) && Q (t+1) x)
      (xor (cell t (x-1) && Q (t+1) (x-1)) ((!cell t (x+1)) && Q t (x-2))))

theorem read_turn (t : Nat) (x : Int) :
    localRead t x=xor (cell (t+1) x) (cell t x) := by
  simp only [localRead,Q,cell,sub_add_cancel,show x-1-1=x-2 by omega,
    show x-2+1=x-1 by omega,show x+1-1=x by omega]
  exact (by decide : ∀ a l c r b : Bool,
    xor (l && c) ((!c) && xor (r && (rule l c r && rule c r b))
      (xor (l && (rule a l c && rule l c r)) ((!r) && (a && l)))) = xor (rule l c r) c) _ _ _ _ _

/-- For fixed singleton backgrounds this operator is linear in the packet f. -/
def step (t : Nat) (f : Field) (x : Int) := xor (f (x-1))
  (xor ((!cell t (x+1)) && f x) ((!cell (t+1) x) && f (x+1)))

def carry (t : Nat) (f : Field) : Nat → Field
  | 0 => f
  | n+1 => step (t+n) (carry t f n)

theorem parity (t n : Nat) (x : Int) :
    carry t (localRead t) n x=xor (cell (t+n+1) x) (cell (t+n) x) := by
  induction n generalizing x with
  | zero => exact read_turn t x
  | succ n ih =>
    rw [carry,step,ih,ih,ih]
    rw [show t+(n+1)=t+n+1 by omega]
    change _ = xor (rule (cell (t+n+1) (x-1)) (cell (t+n+1) x) (cell (t+n+1) (x+1)))
      (rule (cell (t+n) (x-1)) (cell (t+n) x) (cell (t+n) (x+1)))
    exact (by decide : ∀ a b c d e f : Bool,
      xor (xor d a) (xor ((!c) && xor e b) ((!e) && xor f c))=
        xor (rule d e f) (rule a b c)) _ _ _ _ _ _

private theorem killed (t n : Nat) (f : Field) (x : Int)
    (quiet : ∀ y, x-n≤y → y≤x+n → f y=false) : carry t f n x=false := by
  induction n generalizing x with
  | zero => exact quiet x (by omega) (by omega)
  | succ n ih =>
    rw [carry,step,ih (x-1) (fun y l r => quiet y (by omega) (by omega)),
      ih x (fun y l r => quiet y (by omega) (by omega)),
      ih (x+1) (fun y l r => quiet y (by omega) (by omega))]
    simp

/-- A quiet interval in both successive bond snapshots forces a stationary
    update at every site of the inward-shrinking cone. -/
theorem quiet (t n : Nat) (x : Int)
    (off : ∀ y, x-n-2≤y → y≤x+n → Q t y=false ∧ Q (t+1) y=false) :
    cell (t+n+1) x=cell (t+n) x := by
  have z := killed t n (localRead t) x (by
    intro y l r
    simp only [localRead,(off (y-1) (by omega) (by omega)).1,(off y (by omega) (by omega)).2,
      (off (y-1) (by omega) (by omega)).2,(off (y-2) (by omega) (by omega)).1,
      Bool.and_false,Bool.xor_self])
  rw [parity] at z
  exact (by decide : ∀ a b : Bool, xor a b=false → a=b) _ _ z

/-- In the unshrunk interior, a quiet pair of snapshots is locally two-periodic
    in space and contains no adjacent ones (white or checkerboard). -/
theorem quiet_neighbors (t : Nat) (x : Int)
    (off : ∀ y, x-2≤y → y≤x → Q t y=false ∧ Q (t+1) y=false) :
    cell t (x-1)=cell t (x+1) ∧ (cell t x && cell t (x+1))=false := by
  have still := quiet t 0 x (by simpa using off)
  have p := (off (x-1) (by omega) (by omega)).1
  have q := (off x (by omega) (by omega)).1
  change (cell t (x-1) && cell t (x-1+1))=false at p
  rw [sub_add_cancel] at p
  change rule (cell t (x-1)) (cell t x) (cell t (x+1))=cell t x at still
  refine ⟨?_,q⟩
  exact (by decide : ∀ a b c : Bool, (a && b)=false → (b && c)=false → rule a b c=b → a=c) _ _ _ p q still

private theorem late_turn (P T t : Nat) (hp : 0<P) (late_ : T≤t)
    (per : ∀ k≥T,cell (k+P) 0=cell k 0) :
    ∃ n, n+1<P ∧ cell (t+n+1) 0≠cell (t+n) 0 := by
  by_contra! no
  have first (n : Nat) (hn : n<P) : cell (t+n) 0=cell t 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [←Nat.add_assoc,no n (by omega),ih (by omega)]
  have tail (n : Nat) : cell (t+n) 0=cell t 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n<P
      · exact first n hn
      · rw [show t+n=(t+(n-P))+P by omega,per _ (by omega),ih _ (by omega)]
  exact Rule30Prize.center_not_eventually_constant ⟨t,cell t 0, fun j hj => by
    change cell j 0=_
    simpa only [show t+(j-t)=j by omega] using tail (j-t)⟩

/-- At any phase of any hypothetical periodic tail, one of the first P−1
    gate-weighted parity readings of the same two starting snapshots is one. -/
theorem two_row_parity (P T t : Nat) (hp : 0<P) (late_ : T≤t)
    (per : ∀ k≥T,cell (k+P) 0=cell k 0) :
    ∃ n, n+1<P ∧ carry t (localRead t) n 0=true := by
  obtain ⟨n,short,flip⟩ := late_turn P T t hp late_ per
  refine ⟨n,short,?_⟩
  rw [parity]
  exact (by decide : ∀ a b : Bool,a≠b → xor a b=true) _ _ flip

/-- At least one genuine bond in these two snapshots lies close enough to the
    center to seed an exact decoder scan at its own observation age. -/
theorem nearby (P T t : Nat) (hp : 0<P) (late_ : T≤t)
    (per : ∀ k≥T,cell (k+P) 0=cell k 0) :
    ∃ x : Int, -(P:Int)≤x ∧ x≤(P:Int)-2 ∧ (Q t x=true ∨ Q (t+1) x=true) := by
  obtain ⟨n,small,turn⟩ := late_turn P T t hp late_ per
  by_contra! h
  apply turn
  apply quiet
  intro y l r
  obtain ⟨a,b⟩ := h y (by omega) (by omega)
  exact ⟨by simpa using a,by simpa using b⟩

theorem core_anchor (d s P T : Nat) (hp : 0<P) (start : T≤18+d+s)
    (lower : P≤s) (room : s+P+1<d)
    (per : ∀ k≥T,cell (k+P) 0=cell k 0) :
    ∃ j≤1, ∃ x : Int, |x|≤(s+j:Nat) ∧ |x|+(s+j:Nat)<d ∧ Q (18+d+s+j) x=true := by
  obtain ⟨x,l,r,one⟩ := nearby P T _ hp start per
  have bound : |x|≤(P:Int) := abs_le.mpr ⟨l,by omega⟩
  rcases one with a|b
  · exact ⟨0,by decide,x,by omega,by omega,by simpa only [Nat.add_zero] using a⟩
  · exact ⟨1,by decide,x,by omega,by omega,b⟩

end Rule30Submission.Rigidity
