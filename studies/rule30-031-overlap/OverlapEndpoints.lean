import PhaseOverlap
import LiveFilter

namespace Rule30Submission.OverlapEndpoints
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission SourceMemory AncestralSymmetric AncestralTest

def state (P t : Nat) := balanced (Synthesis.discrepancy P) t
def emission (P t : Nat) := balanced (lagged P) t

private theorem step (P t : Nat) : state P (t+1)=add (L (state P t)) (emission P t) := by
  funext x
  unfold state emission balanced
  rw [show t+1+4=t+4+1 by omega,show t+1+2=t+2+1 by omega,
    ShearObserver.forced P (t+4) x,ShearObserver.forced P t x,
    ShearObserver.forced P (t+2) (x-2),ShearObserver.forced P (t+2) (x+2)]
  simp only [L,three,add]
  ring_nf
  let _ : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
  ac_rfl

private theorem run_add (a b : Field) (n : Nat) (x : Int) :
    run (add a b) n x=xor (run a n x) (run b n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [run,L,three,ih,Bool.xor_left_comm,Bool.xor_comm]

private theorem forward (a : Field) (n : Nat) (x : Int) :
    run (L a) n x=run a (n+1) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [run,L,three,ih]

def snapshot (P t n : Nat) := run (state P t) n 0
def frozen (P t n : Nat) := run (emission P t) n 0

private theorem adjacent (P t n : Nat) :
    xor (snapshot P t (n+1)) (snapshot P (t+1) n)=frozen P t n := by
  simp only [snapshot,frozen,step P t,run_add,forward]
  exact (by decide : ∀ a b : Bool, xor a (xor a b)=b) _ _

/-- The two independently nonperiodic filtered source traces are already
    exactly the differences of three co-terminal genuine initial-state
    readouts. No additional future emission is involved in these differences. -/
theorem endpoints (P t n : Nat) :
    xor (snapshot P t (n+2)) (snapshot P (t+1) (n+1))=frozen P t (n+1) ∧
    xor (snapshot P (t+1) (n+1)) (snapshot P (t+2) n)=frozen P (t+1) n :=
  ⟨adjacent P t (n+1),adjacent P (t+1) n⟩

/-- All emissions from the named physical start onward, kept on the actual
    singleton trajectory and continuously injected. -/
def future (P A : Nat) : Nat→Field
  | 0 => fun _=>false
  | n+1 => add (L (future P A n)) (emission P (A+n))

private theorem exact (P A n : Nat) (x : Int) :
    state P (A+n) x=xor (run (state P A) n x) (future P A n x) := by
  induction n generalizing x with
  | zero => simp [run,future]
  | succ n ih =>
    rw [show A+(n+1)=A+n+1 by omega,step]
    simp only [future,run,add,L,three,ih]
    simp only [Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]

/-- Under perpetual center agreement the same actual correction at the end
    and the very same future-emission field occur in all three decompositions.
    The initial-state terms differ, precisely by the two frozen emissions. -/
theorem simultaneous (P T t n : Nat) (late_ : T≤t)
    (rep : ∀s≥T,cell (s+P) 0=cell s 0) :
    let C:=Scale.response (lagged P) 2 (t+2+n+2) 0
    let G:=future P (t+2) n 0
    C=xor (snapshot P (t+2) n) G ∧
    C=xor (xor (snapshot P (t+1) (n+1)) (frozen P (t+1) n)) G ∧
    C=xor (xor (xor (snapshot P t (n+2)) (frozen P t (n+1))) (frozen P (t+1) n)) G := by
  obtain ⟨a,b⟩:=endpoints P t n
  have e:=exact P (t+2) n 0
  have c:=LiveFilter.silent P T rep (t+2+n) (by omega)
  change state P (t+2+n) 0=_ at c
  rw [c] at e
  change _=xor (snapshot P (t+2) n) _ at e
  dsimp only
  exact ⟨e,(by decide : ∀ a b f g c : Bool, xor a b=f → c=xor b g → c=xor (xor a f) g)
    _ _ _ _ _ b e,(by decide : ∀ a b c f h g z : Bool, xor a b=f → xor b c=h → z=xor c g →
      z=xor (xor (xor a f) h) g) _ _ _ _ _ _ _ a b e⟩

end Rule30Submission.OverlapEndpoints
