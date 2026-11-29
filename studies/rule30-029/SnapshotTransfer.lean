import Decoder

namespace Rule30Submission.SnapshotTransfer
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.PeriodEcho
open Rule30Submission.SourceDecoder Rule30Submission.NestTransfer

/-- Dyadic transfer driven only by two bond snapshots, their right cutoff,
    and a specified mask on fine spacetime. -/
def packetBlock (keep : History) : Nat → Packet → Nat → Int → Bool
  | 0,p,t,x => keep t x && p.now x
  | r+1,p,t,x =>
    let h : Nat:=2^r
    xor (xor (packetBlock keep r (advance p h) (t+h) x) (packetBlock keep r p t x))
      (xor (packetBlock keep r p t (x-h)) (packetBlock keep r p t (x+h)))

def selected (u keep : History) (t : Nat) (x : Int) := keep t x && emission u t x

theorem block_exact (u keep : History) (law : Genuine u) (r t : Nat) (R x : Int) (h : Clear (u t) R) :
    packetBlock keep r (capture u t R) t x=response (selected u keep) (2^r) t x := by
  induction r generalizing t R x with
  | zero => rfl
  | succ r ih =>
    rw [packetBlock, (at_age u law t R h (2^r)).1,
      ih (t+2^r) (R+((2^r:Nat):Int)) x (at_age u law t R h (2^r)).2,
      ih t R x h,ih t R (x-↑(2^r:Nat)) h,ih t R (x+↑(2^r:Nat)) h,
      show 2^(r+1)=2*2^r by rw [Nat.pow_succ,Nat.mul_comm],arbitrary_double,power_echo]

private theorem shifted (q : History) (d A t : Nat) (x : Int) :
    response (fun j => q (A+j)) d t x=response q d (A+t) x := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,show A+(t+1)=A+t+1 by omega,ih,jh]

/-- Any positive odd factor can remain in the coarser response. There is no
    free choice of the source for a later dyadic block. -/
theorem multiple (u keep : History) (law : Genuine u) (A r m : Nat) (R : Int) (h : Clear (u A) R) :
    let d:=2^r
    response (selected u keep) (d*m) A 0 =
      response (fun n x => packetBlock keep r (advance (capture u A R) (d*n)) (A+d*n) ((d:Int)*x)) m 0 0 := by
  dsimp only
  let q:= selected u keep
  let moved : History := fun j => q (A+j)
  have coarse := tower r moved m 0 0
  simp only [Nat.mul_zero,Int.mul_zero] at coarse
  have start := shifted q (2^r*m) A 0 0
  rw [Nat.add_zero] at start
  refine start.symm.trans (coarse.trans ?_)
  congr 1
  funext n x
  have tile := tower r moved 1 n x
  simp only [Nat.mul_one,response] at tile
  have hx := at_age u law A R h (2^r*n)
  rw [hx.1,block_exact u keep law r _ _ _ hx.2]
  exact tile.symm.trans (shifted q (2^r) A (2^r*n) _)

def cone (A t : Nat) (x : Int) := decide (|x|≤(t:Int)-A)

theorem singleton_core (A r m : Nat) :
    let d:=2^r
    response (Interior.core A) (d*m) A 0 =
      response (fun n x => packetBlock (cone A) r
        (advance ⟨(A:Int),Q A,Q (A+1)⟩ (d*n)) (A+d*n) ((d:Int)*x)) m 0 0 := by
  have agreement : selected cell (cone A)=Interior.core A := by
    funext t x
    by_cases include_ : |x|≤(t:Int)-A <;> simp [selected,cone,emission,Interior.core,Q,include_]
  have law : Genuine cell := by intro t i; rfl
  have h := multiple cell (cone A) law A r m (A:Int) (cell_eq_false_of_gt A)
  rw [agreement] at h
  exact h

/-- The source-only initial state can be given independently of any later cells. -/
def initial : Packet := ⟨0,fun _ => false,fun x => decide (x= -1 ∨ x=0)⟩

theorem initial_exact : initial=capture cell 0 0 := by
  have oneRow (x : Int) : cell 1 x=decide (x= -1 ∨ x=0 ∨ x=1) := by
    by_cases a : x= -1
    · subst x; decide
    by_cases b : x=0
    · subst x; decide
    by_cases c : x=1
    · subst x; decide
    simp [cell,rule,a,b,c,show x-1≠0 by omega,show x+1≠0 by omega]
  have a : emission cell 0=fun _ => false := by
    funext x
    simp [emission,cell]
    omega
  have b : emission cell 1=fun x => decide (x= -1 ∨ x=0) := by
    funext x
    by_cases a : x= -1
    · subst x; decide
    by_cases b : x=0
    · subst x; decide
    by_cases c : x=1
    · subst x; decide
    simp [emission,oneRow,a,b,c]
  simp [initial,capture,a,b]

theorem anchored (A : Nat) : advance initial A=capture cell A (A:Int) := by
  rw [initial_exact]
  simpa only [Nat.zero_add,Int.zero_add] using
    (at_age cell (fun _ _ => rfl) 0 0 (cell_eq_false_of_gt 0) A).1

-- All genuine late source packets in this formula descend from the same two
-- explicitly specified bond rows at age zero.
theorem from_singleton (A r m : Nat) :
    response (Interior.core A) (2^r*m) A 0 =
      response (fun n x => packetBlock (cone A) r
        (advance (advance initial A) (2^r*n)) (A+2^r*n) (((2^r:Nat):Int)*x)) m 0 0 := by
  rw [anchored]
  exact singleton_core A r m

end Rule30Submission.SnapshotTransfer
