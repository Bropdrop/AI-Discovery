import TimingCertificate

namespace Rule30Submission.JointTiming
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Pair := Bool × Bool

def parity (f : Fin 4→Bool) := xor (xor (f 0) (f 1)) (xor (f 2) (f 3))

def square (a b c d : Pair) :=
  (a != b) && (a != c) && (a != d) && (b != c) && (b != d) && (c != d)

/-- The launch correction to the western depth-two input after the center
and its next reading have been supplied. -/
def curve (c n : Bool) (e : Pair) :=
  if n then (!c && e.1) else if c then (e.1 || e.2) else (!e.1 && e.2)

private theorem transfer (x : Int→Bool) (p : Int) : evol x 2 p =
    xor (x (p-2)) (curve (x p) (evol x 1 p) (x (p+1),x (p+2))) := by
  simp only [evol,show p-1-1=p-2 by omega,show p-1+1=p by omega,show p+1-1=p by omega,show p+1+1=p+2 by omega]
  exact (by decide : ∀a b c d e : Bool,
    rule (rule a b c) (rule b c d) (rule c d e)=xor a (curve c (rule b c d) (d,e))) _ _ _ _ _

private theorem rect (c n : Bool) (e : Fin 4→Pair)
    (a : parity (fun i=>(e i).1)=false) (b : parity (fun i=>(e i).2)=false) :
    parity (fun i=>curve c n (e i)) = (!n && square (e 0) (e 1) (e 2) (e 3)) := by
  revert a b
  exact (by decide +kernel : ∀ (a b c d : Pair) (s n : Bool),
    xor (xor a.1 b.1) (xor c.1 d.1)=false → xor (xor a.2 b.2) (xor c.2 d.2)=false →
    xor (xor (curve s n a) (curve s n b)) (xor (curve s n c) (curve s n d))=
      (!n && square a b c d)) _ _ _ _ _ _

private theorem coordinates (e : Fin 4→Pair) (full : square (e 0) (e 1) (e 2) (e 3)=true) :
    parity (fun i=>(e i).1)=false ∧ parity (fun i=>(e i).2)=false := by
  exact (by decide +kernel : ∀a b c d : Pair,square a b c d=true →
    xor (xor a.1 b.1) (xor c.1 d.1)=false ∧ xor (xor a.2 b.2) (xor c.2 d.2)=false) _ _ _ _ full

/-- Characteristic-two mixed term on four launches of one common center
phase. A degenerate rectangle cancels; a full square contributes precisely
when the next center is white. This is read two ticks later at the same site. -/
theorem rectangle (X : Fin 4→Int→Bool) (p : Int) (c n : Bool)
    (phase : ∀i,X i p=c ∧ evol (X i) 1 p=n)
    (first : parity (fun i=>X i (p+1))=false) (second : parity (fun i=>X i (p+2))=false) :
    let e:=fun i=>(X i (p+1),X i (p+2))
    parity (fun i=>evol (X i) 2 p) =
    xor (parity (fun i=>X i (p-2))) (!n && square (e 0) (e 1) (e 2) (e 3)) := by
  dsimp only
  let e:=fun i=>(X i (p+1),X i (p+2))
  have exp (i : Fin 4) : evol (X i) 2 p=xor (X i (p-2)) (curve c n (e i)) := by
    rw [transfer,(phase i).1,(phase i).2]
  have lin : ∀ a b c d q r s t : Bool,
      xor (xor (xor a q) (xor b r)) (xor (xor c s) (xor d t)) =
      xor (xor (xor a b) (xor c d)) (xor (xor q r) (xor s t)) := by decide
  change parity (fun i=>evol (X i) 2 p)= xor (parity (fun i=>X i (p-2))) (!n && square (e 0) (e 1) (e 2) (e 3))
  rw [←rect c n e first second]
  simp only [parity,exp]
  exact lin _ _ _ _ _ _ _ _

/-- As a necessary condition on every four phase-aligned visits, if every
eastern two-bit word occurs and the common next center is white, then an
even western depth-two parity rules out common center readings two steps on. -/
theorem full_square (X : Fin 4→Int→Bool) (p : Int) (c n : Bool)
    (phase : ∀i,X i p=c ∧ evol (X i) 1 p=n)
    (full : let e:=fun i=>(X i (p+1),X i (p+2)); square (e 0) (e 1) (e 2) (e 3)=true) :
    parity (fun i=>evol (X i) 2 p)=xor (parity (fun i=>X i (p-2))) (!n) := by
  let e:=fun i=>(X i (p+1),X i (p+2))
  obtain ⟨a,b⟩:=coordinates e full
  have res:=rectangle X p c n phase a b
  simpa only [full,Bool.and_true] using res

private theorem restart (a : Nat) : ∀ t p,evol (cell a) t p=cell (a+t) p := by
  intro t
  induction t with
  | zero => simp [evol]
  | succ t ih => intro p;rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

/-- A finite certificate from four consecutive visits, hence three overlapping
comparisons. The failing period-P comparison is itself at the stationary center. -/
theorem lag_witness (a P T : Nat) (late : T≤a) (c : Bool)
    (phase : ∀i : Fin 4,cell (a+i.val*P) 0=c ∧ cell (a+i.val*P+1) 0=false)
    (full : let e:=fun i : Fin 4=>(cell (a+i.val*P) 1,cell (a+i.val*P) 2); square (e 0) (e 1) (e 2) (e 3)=true)
    (west : parity (fun i=>cell (a+i.val*P) (-2))=false) :
    ∃j<3, let t:=a+j*P+2; T≤t ∧ cell (t+P) 0≠cell t 0 := by
  let X:=fun i : Fin 4=>cell (a+i.val*P)
  have odd:=full_square X 0 c false (by simpa only [X,restart] using phase) full
  change parity (fun i=>evol (X i) 2 0)=xor (parity (fun i=>cell (a+i.val*P) (-2))) (!false) at odd
  have on : parity (fun i=>cell (a+i.val*P+2) 0)=true := by simpa only [X,restart,west,Bool.not_false,Bool.false_xor] using odd
  by_contra! never
  have eq (j : Nat) (h : j<3) : cell (a+(j+1)*P+2) 0=cell (a+j*P+2) 0 := by
    rw [Nat.succ_mul,show a+(j*P+P)+2=a+j*P+2+P by omega]
    by_contra neq
    exact never j h ⟨by omega,neq⟩
  have even : parity (fun i=>cell (a+i.val*P+2) 0)=false := by
    change xor (xor (cell (a+0*P+2) 0) (cell (a+1*P+2) 0)) (xor (cell (a+2*P+2) 0) (cell (a+3*P+2) 0))=false
    rw [eq 0 (by decide),eq 2 (by decide)];simp
  simp [on] at even

end Rule30Submission.JointTiming
