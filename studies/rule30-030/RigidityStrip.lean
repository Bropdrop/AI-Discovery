import Rigidity

namespace Rule30Submission.RigidityStrip
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30Submission.SourceMemory Rule30Submission.SourceDecoder

private theorem anchor (T : Nat) (R : Int) : ∃ a≥T, Q a R=true := by
  by_contra! none
  have falls (a : Nat) (late_ : T≤a) (on : cell a (R+1)=true) : cell (a+1) (R+1)=true := by
    have mark : Q a R=false := by simpa using none a late_
    simp only [Q,on,Bool.and_true] at mark
    change rule (cell a (R+1-1)) (cell a (R+1)) (cell a (R+1+1))=true
    rw [add_sub_cancel_right,mark,on]
    rfl
  by_cases seen : ∃ a≥T,cell a (R+1)=true
  · obtain ⟨a,late_,on⟩ := seen
    have tail (k : Nat) : cell (a+k) (R+1)=true := by
      induction k with
      | zero => exact on
      | succ k ih => exact falls (a+k) (by omega) ih
    exact no_column_eventually_constant (R+1) ⟨a,true,fun t ht => by
      simpa only [show a+(t-a)=t by omega] using tail (t-a)⟩
  · push Not at seen
    exact no_column_eventually_constant (R+1) ⟨T,false,fun t h => by simpa using seen t h⟩

/-- The two measured bond snapshots propagate a known cell interval without
    spending a western cell on every update. Only the eastern end contracts. -/
def update (p q : Field) (x : Int) (c r : Bool) :=
  if c then !(p (x-1)) else if r then q x else xor (p (x-2)) (q (x-1))

theorem next_cell (t : Nat) (x : Int) :
    update (Q t) (Q (t+1)) x (cell t x) (cell t (x+1))=cell (t+1) x := by
  simp only [update,Q,cell,sub_add_cancel,show x-1-1=x-2 by omega,
    show x-2+1=x-1 by omega,show x+1-1=x by omega]
  exact (by decide : ∀ a l c r b : Bool,
    (if c then !(l && c) else if r then (rule l c r && rule c r b)
      else xor (a && l) (rule a l c && rule l c r))=rule l c r) _ _ _ _ _

-- The known black pair fixes the eastern initial state of the scan. The
-- observations at both ages need be matched only inside [L,R].
private theorem matched_rows (t P : Nat) (L R j : Int) (left_ : L≤j) (right_ : j≤R)
    (hit : Q t j=true)
    (obs : ∀ (z : Int), L ≤ z → z ≤ R → Q (t+P) z=Q t z ∧ Q (t+P+1) z=Q (t+1) z) :
    ∀ y,L+1≤y → y≤j+1 → cell (t+P) y=cell t y := by
  have bt : Q (t+P) j=true := ((obs j left_ right_).1).trans hit
  have both (a : Nat) (h : Q a j=true) : cell a j=true ∧ cell a (j+1)=true :=
    Bool.and_eq_true_iff.mp h
  have law : Genuine cell := fun _ _ => rfl
  have id (a : Nat) (y : Int) : recover (Q a) (Q (a+1)) y (cell a (y+1)) (cell a (y+2))=cell a y :=
    decode_cell cell law a y
  have go (n : Nat) (lim : L+1≤j-n) :
      cell (t+P) (j-n)=cell t (j-n) ∧ cell (t+P) (j-n+1)=cell t (j-n+1) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,sub_zero] using
        And.intro ((both _ bt).1.trans (both _ hit).1.symm) ((both _ bt).2.trans (both _ hit).2.symm)
    | succ n ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      let y:=j-((n+1:Nat):Int)
      have a' : cell (t+P) (y+1)=cell t (y+1) := by simpa only [show y+1=j-n by dsimp [y]; omega] using a
      have b' : cell (t+P) (y+2)=cell t (y+2) := by simpa only [show y+2=j-n+1 by dsimp [y]; omega] using b
      refine ⟨?_,a'⟩
      change cell (t+P) y=cell t y
      rw [←id (t+P) y,←id t y]
      simp only [recover,a',b',(obs y (by dsimp [y]; omega) (by dsimp [y]; omega)).1,
        (obs y (by dsimp [y]; omega) (by dsimp [y]; omega)).2,
        (obs (y-1) (by dsimp [y]; omega) (by dsimp [y]; omega)).1,
        (obs (y+1) (by dsimp [y]; omega) (by dsimp [y]; omega)).2]
  intro y yl yr
  by_cases top : y=j+1
  · subst y; exact (both _ bt).2.trans (both _ hit).2.symm
  have idx : j-((j-y).toNat:Int)=y := by omega
  simpa only [idx] using (go (j-y).toNat (by omega)).1

private theorem future (a P s : Nat) (L R x : Int)
    (per : ∀ t≥a, ∀ y : Int,L≤y → y≤R → Q (t+P) y=Q t y)
    (start : ∀ y,L+1≤y → y≤R+1 → cell (a+P) y=cell a y)
    (left_ : L+2≤x) (right_ : x+s≤R+1) :
    cell (a+P+s) x=cell (a+s) x := by
  induction s generalizing x with
  | zero => exact start _ (by omega) (by omega)
  | succ s ih =>
    rw [show a+P+(s+1)=a+P+s+1 by omega, show a+(s+1)=a+s+1 by omega,
      ←next_cell (a+P+s) x,←next_cell (a+s) x,
      ih x left_ (by omega),ih (x+1) (by omega) (by omega)]
    simp only [update,show a+P+s=a+s+P by omega,show a+s+P+1=a+s+1+P by omega,
      per (a+s) (by omega) (x-1) (by omega) (by omega),
      per (a+s) (by omega) (x-2) (by omega) (by omega),
      per (a+s+1) (by omega) x (by omega) (by omega),
      per (a+s+1) (by omega) (x-1) (by omega) (by omega)]

/-- No translated strip of P+2 actual stationary bond columns can share a lag
    P forever. The first and last columns have coordinates L and L+P+1. -/
theorem mismatch (P T : Nat) (hp : 0<P) (L : Int) :
    ∃ t≥T, ∃ x : Int,L≤x ∧ x≤L+P+1 ∧ Q (t+P) x≠Q t x := by
  by_contra! per
  let R:=L+(P:Int)+1
  obtain ⟨a,late_,hit⟩ := anchor T R
  have start (k : Nat) : Q (a+k*P) R=true := by
    induction k with
    | zero => simpa using hit
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,per _ (by omega) R (by dsimp [R]; omega) (le_refl _),ih]
  have read (k : Nat) := matched_rows (a+k*P) P L R R (by dsimp [R]; omega) (le_refl _) (start k)
    (fun i l r => ⟨per _ (by omega) _ l r,by
      rw [show a+k*P+P+1=(a+k*P+1)+P by omega]
      exact per _ (by omega) _ l r⟩)
  have column (x : Int) (lo : L+2≤x) (hi : x≤L+3) : EventuallyPeriodic (fun t => cell t x) := by
    refine ⟨a,P,hp,?_⟩
    intro t time
    let k:=(t-a)/P
    let s:=(t-a)%P
    have small : s<P := Nat.mod_lt _ hp
    have decomp : t=a+k*P+s := by
      have z:=Nat.mod_add_div (t-a) P
      rw [Nat.mul_comm P _] at z
      dsimp [k,s]; omega
    have copy := future (a+k*P) P s L R x (fun m hm y l r => per m (by omega) y l r)
      (read k) lo (by dsimp [R]; omega)
    rw [show a+k*P+P+s=t+P by omega,←decomp] at copy
    exact copy
  exact not_adjacent (L+2) (column _ (by omega) (by omega)) (column _ (by omega) (by omega))

private theorem thresholds (p n : Nat) (L : Int)
    (each : ∀ j<n, ∃ T,∀ t≥T,Q (t+p) (L+j)=Q t (L+j)) :
    ∃ T,∀ j<n,∀ t≥T,Q (t+p) (L+j)=Q t (L+j) := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨a,all⟩ := ih (fun j h => each j (by omega))
    obtain ⟨b,last⟩ := each n (by omega)
    refine ⟨max a b,?_⟩
    intro j small t late_
    by_cases end_ : j=n
    · subst j; exact last _ (by omega)
    · exact all _ (by omega) _ (by omega)

theorem fixed_site (P : Nat) (hp : 0<P) (L : Int) :
    ∃ x : Int,L≤x ∧ x≤L+P+1 ∧ ∀ T,∃ t≥T,Q (t+P) x≠Q t x := by
  by_contra! fails
  obtain ⟨T,all⟩ := thresholds P (P+2) L (fun j h => fails (L+j) (by omega) (by omega))
  obtain ⟨t,late_,x,l,r,bad⟩ := mismatch P T hp L
  have hit := all (x-L).toNat (by omega) t late_
  rw [show L+((x-L).toNat:Int)=x by omega] at hit
  exact bad hit

/-- Each translated interval of M!+2 bonds contains a single stationary source
    stream rejecting every proposed lag 1,…,M, with arbitrary transients. -/
theorem complexity (M : Nat) (L : Int) :
    ∃ x : Int,L≤x ∧ x≤L+M.factorial+1 ∧
      ∀ p, 0<p → p≤M → ∀ T, ∃ t≥T,Q (t+p) x≠Q t x := by
  obtain ⟨x,l,r,fail⟩ := fixed_site M.factorial (Nat.factorial_pos _) L
  refine ⟨x,l,r,?_⟩
  intro p hp bound T
  by_contra! repeats
  obtain ⟨k,h⟩ := Nat.dvd_factorial hp bound
  have all (n t : Nat) (ht : T≤t) : Q (t+p*n) x=Q t x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,repeats _ (by omega),ih]
  obtain ⟨t,ht,diff⟩ := fail T
  exact diff (by simpa only [h] using all k t ht)

end Rule30Submission.RigidityStrip
