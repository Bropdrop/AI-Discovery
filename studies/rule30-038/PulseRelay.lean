import Pulse

namespace Rule30Submission.PulseRelay
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.BlackPulse

private theorem white_head (x : Int→Bool) (p : Int) (a q : Nat)
    (entry : radius x a p=0) (white : ∀ j<q,evol x (a+j) p=false)
    (s : Nat) (pos : 1≤s) (cap : s≤q) : evol x (a+s) (p+1)=true := by
  exact (Arrival.white_read x a p s (fun j hj=>white j (by omega))).mpr
    ⟨2,by omega,by omega,(captured x a p).mp entry |>.2⟩

/-- Starting in the 01 state, at least 19 white ticks force latency exactly five
at the next black onset, independently of the eastern exterior. -/
theorem five (x : Int→Bool) (p : Int) (a q : Nat) (entry : radius x a p=0)
    (wide : 19≤q) (white : ∀ j<q,evol x (a+j) p=false) : radius x (a+q) p=5 := by
  have b:=white_head x p a q entry white
  have h:=Rule30FiniteBlackRuns.black_shield x (p+1) 2 (a+(q-18)) (by
    intro j hj
    rw [show a+(q-18)+j=a+(q-18+j) by omega]
    exact b _ (by omega) (by omega))
  have one:=h 1 (by decide) (by decide)
  have two:=h 2 (by decide) (by decide)
  have atime : a+(q-18)+9*2=a+q:=by omega
  rw [atime] at one two
  have a2 : evol x (a+q) (p+2)=false:=by convert one.1 using 2; omega
  have a3 : evol x (a+q) (p+3)=true:=by convert one.2 using 2; omega
  have a4 : evol x (a+q) (p+4)=false:=by convert two.1 using 2; omega
  have a5 : evol x (a+q) (p+5)=true:=by convert two.2 using 2; omega
  unfold radius
  rw [b _ (by omega) le_rfl,a2,a3,a4,a5]
  apply (show ∀ f g : Bool,latency true false true false true f g=5 by decide)

/-- A positive white block and its following black block return 01 to 01
under either of two independent inequalities. -/
theorem relay (x : Int→Bool) (p : Int) (a q r : Nat) (entry : radius x a p=0)
    (white : ∀j<q,evol x (a+j) p=false) (black : ∀j<r,evol x (a+q+j) p=true)
    (lengths : 9≤r ∨ (19≤q ∧ 5≤r)) : radius x (a+q+r) p=0 := by
  rw [countdown _ _ _ _ black]
  rcases lengths with many|⟨wide,enough⟩
  · have := bounded x (a+q) p; omega
  · rw [five x p a q entry wide white]; omega

/-- A single nine-black anchor suffices for all later blocks. White and black
lengths may vary between visits. A finite left edge rules out a periodic column
on any such infinite schedule. -/
theorem anchored (x : Int→Bool) (lo p : Int) (left : x lo=true)
    (vac : ∀ z,z<lo → x z=false) (t q r : Nat→Nat)
    (floor : 9≤t 0) (anchor9 : ∀j<9,evol x (t 0-9+j) p=true)
    (next : ∀n,t n+q n+r n=t (n+1)) (positive : ∀n,0<q n)
    (white : ∀n j,j<q n → evol x (t n+j) p=false)
    (black : ∀n j,j<r n → evol x (t n+q n+j) p=true)
    (lengths : ∀n,9≤r n ∨ (19≤q n ∧ 5≤r n)) :
    ¬EventuallyPeriodic (fun s=>evol x s p) := by
  have entry (n : Nat) : radius x (t n) p=0 := by
    induction n with
    | zero =>
      have e:=countdown x (t 0-9) p 9 anchor9
      rw [show t 0-9+9=t 0 by omega] at e
      have := bounded x (t 0-9) p; omega
    | succ n ih => rw [←next]; exact relay x p _ _ _ ih (white n) (black n) (lengths n)
  have posr (n : Nat) : 0<r n:=by rcases lengths n with h|h <;> omega
  have cover (s : Nat) (late : t 0<s) : ∃ n,t n<s ∧ s≤t (n+1) := by
    classical
    have tall (k : Nat) : k≤t k:=by
      induction k with
      | zero => omega
      | succ k ih => have := next k; have := positive k; omega
    have some : ∃ k,s≤t k:=⟨s,tall s⟩
    let k:=Nat.find some
    have after_ : s≤t k:=Nat.find_spec some
    have before_ (i : Nat) (less : i<k) : t i<s:=by
      have := Nat.find_min some less; omega
    cases eq : k with
    | zero => rw [eq] at after_; omega
    | succ n => exact ⟨n,before_ _ (by omega),by simpa [eq] using after_⟩
  have forced (s : Nat) (late : t 0<s) (w : evol x s p=false) :
      evol x s (p+1)= !(evol x (s-1) p) := by
    obtain ⟨n,lt,le⟩:=cover s late
    have ne:=next n
    have nonzero:=posr n
    by_cases end_ : s=t (n+1)
    · have old:=black n (r n-1) (by omega)
      rw [show t n+q n+(r n-1)=s-1 by omega] at old
      rw [old,end_]
      exact ((captured _ _ _).mp (entry _)).1
    have small : s<t n+q n:=by
      by_contra! bad
      have on:=black n (s-(t n+q n)) (by omega)
      rw [show t n+q n+(s-(t n+q n))=s by omega,w] at on; contradiction
    have old:=white n (s-1-t n) (by omega)
    rw [show t n+(s-1-t n)=s-1 by omega] at old
    have head:=white_head x p (t n) (q n) (entry n) (white n) (s-t n) (by omega) (by omega)
    simpa [old,show t n+(s-t n)=s by omega] using head
  rintro ⟨T,P,hP,clock⟩
  apply Rule30FiniteMaskedJen.masked_jen left vac p (T:=max (t 0+1) (T+1)) hP
  · intro s hs;exact clock s (by omega)
  · intro s hs w
    have w2 : evol x (s+P) p=false := (clock s (by omega)).trans w
    rw [forced _ (by omega) w2, forced _ (by omega) w,
      show s+P-1=s-1+P by omega]
    exact congrArg Bool.not (clock (s-1) (by omega))

end Rule30Submission.PulseRelay
