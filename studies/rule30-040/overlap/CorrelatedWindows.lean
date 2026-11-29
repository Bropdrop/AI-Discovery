import Ruliology.CellularAutomata.Rule30MaskedJen
import Mathlib.Tactic

namespace Rule30Submission.CorrelatedWindows
open Ruliology.CellularAutomata Rule30Jen

/-- XOR of n consecutive phase samples of f at stride P, starting at a. -/
def block (f : Nat→Bool) (P a : Nat) : Nat→Bool
  | 0 => false
  | n+1 => xor (f a) (block f P (a+P) n)

/-- Two consecutive blocks with the same stride have just two unshared ages. -/
theorem slide (f : Nat→Bool) (P a n : Nat) :
    xor (block f P a n) (block f P (a+P) n)=xor (f a) (f (a+n*P)) := by
  induction n generalizing a with
  | zero => simp [block]
  | succ n ih =>
    have cancel : ∀a b c d : Bool,xor (xor a b) (xor c d)=xor (xor a c) (xor b d) := by decide
    simp only [block,cancel (f a) _ (f (a+P)),ih (a+P),Nat.succ_mul]
    rw [show a+P+n*P=a+(n*P+P) by omega]
    exact (by decide : ∀a b c : Bool, xor (xor a b) (xor b c)=xor a c) _ _ _

def emptyPair (t : Nat) : Bool := !(cell t 1 || cell t 2)

/-- At a white next center, the sum of the two western cells already equals
the XOR of the second center output and the next eastern neighbor. -/
theorem white_identity (t : Nat) (white : cell (t+1) 0=false) :
    xor (cell t (-2)) (cell t (-1)) = xor (cell (t+2) 0) (cell (t+1) 1) := by
  change rule (cell t (-1)) (cell t 0) (cell t 1)=false at white
  change _= xor (rule (rule (cell t (-2)) (cell t (-1)) (cell t 0))
    (rule (cell t (-1)) (cell t 0) (cell t 1)) (rule (cell t 0) (cell t 1) (cell t 2)))
    (rule (cell t 0) (cell t 1) (cell t 2))
  exact (by decide : ∀a b c d e : Bool,rule b c d=false → xor a b =
    xor (rule (rule a b c) (rule b c d) (rule c d e)) (rule c d e)) _ _ _ _ _ white

/-- With proposed period P, any two overlapping n-sample blocks of this
kind have only two unshared ages. Arbitrarily late, some such pair MUST
change its count of empty eastern words modulo two, and exactly one of its
two western column parities changes on that SAME pair. The start is bounded.
In particular at n=4 the two blocks cannot both contain the full eastern square. -/
theorem mandatory (P T a n : Nat) (pos : 0<P) (many : 0<n) (late : T≤a)
    (clock : ∀t,T≤t → cell (t+P) 0=cell t 0) :
    ∃ A, a≤A ∧ A<2*a+n*P+1 ∧ cell (A+1) 0=false ∧
      block emptyPair P A n≠block emptyPair P (A+P) n ∧
      let d:=fun x : Int => xor (block (fun t=>cell t x) P A n)
                                    (block (fun t=>cell t x) P (A+P) n)
      xor (d (-2)) (d (-1))=true := by
  have periods (k t : Nat) (ht : T≤t) : cell (t+k*P) 0=cell t 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,clock _ (by omega),ih]
  let N:=a+n*P+1
  obtain ⟨s,lo,hi,hwhite,split_⟩:=Rule30MaskedJen.periodic_window (P:=n*P) (T:=T)
    (Nat.mul_pos many pos) (periods n) N (by dsimp [N];omega)
  let A:=s-(n*P+1)
  have start : a≤A := by dsimp [A,N] at *;omega
  have last_ : A+n*P+1=s := by dsimp [A,N] at *;omega
  have older : s-n*P=A+1 := by omega
  have both (j : Nat) : cell (A+n*P+j) 0=cell (A+j) 0 := by
    rw [show A+n*P+j=A+j+n*P by omega,periods n (A+j) (by omega)]
  have w₁ : cell (A+n*P+1) 0=false := last_ ▸ hwhite
  have w₀ : cell (A+1) 0=false := (both 1).symm.trans w₁
  have fork : cell (A+1) 1≠cell (A+n*P+1) 1 := by
    rw [last_,←older];exact split_.symm
  have far : emptyPair A≠emptyPair (A+n*P) := by
    change xor (cell A 0) (cell A 1 || cell A 2) ≠
         xor (cell (A+n*P) 0) (cell (A+n*P) 1 || cell (A+n*P) 2) at fork
    rw [periods n A (by omega)] at fork
    intro same
    have elim : ∀ c b d : Bool, (!b)=(!d) → xor c b=xor c d := by decide
    exact fork (elim _ _ _ same)
  have left:=white_identity A w₀
  have right:=white_identity (A+n*P) w₁
  rw [both 2] at right
  have unequal : xor (cell A (-2)) (cell A (-1)) ≠ xor (cell (A+n*P) (-2)) (cell (A+n*P) (-1)) := by
    rw [left,right];exact fun eq=>fork (Bool.xor_right_inj.mp eq)
  refine ⟨A,start,by dsimp [N] at hi;omega,w₀,?_,?_⟩
  · intro same
    have edge:=slide emptyPair P A n
    rw [same] at edge
    exact far ((by decide : ∀ x b c : Bool,xor x x=xor b c → b=c) _ _ _ edge)
  · dsimp only
    rw [slide,slide]
    exact (by decide : ∀a b c d : Bool,xor a b≠xor c d → xor (xor a c) (xor b d)=true) _ _ _ _ unequal

end Rule30Submission.CorrelatedWindows
