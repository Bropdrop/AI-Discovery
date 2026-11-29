import Diamond

namespace Rule30Submission.Scale
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.PeriodEcho Rule30Submission.Diamond

theorem echo_add (n : Nat) (f g : Nat → Bool) (t : Nat) :
    echo n (fun s => xor (f s) (g s)) t = xor (echo n f t) (echo n g t) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => simp only [echo]; exact (by decide : ∀ a b c d : Bool,
      xor (xor a b) (xor c d)=xor (xor a c) (xor b d)) _ _ _ _
  | more n ih jh =>
    simp only [echo,jh,ih]
    exact (by decide : ∀ a b c d e f : Bool,
      xor (xor (xor a b) (xor c d)) (xor e f) = xor (xor (xor a c) e) (xor (xor b d) f)) _ _ _ _ _ _

theorem product (m k : Nat) (f : Nat → Bool) (t : Nat) :
    echo m (echo (m+k) f) t = xor (echo (2*m+k) f t) (echo k f t) := by
  induction m using Nat.twoStepInduction generalizing k t with
  | zero => simp [echo]
  | one =>
    simp only [show 2*1+k=k+2 by omega,show 1+k=k+1 by omega]
    change xor (echo (k+1) f (t+1)) (echo (k+1) f t)=xor (echo (k+2) f t) (echo k f t)
    rw [echo]; simp
  | more m ih jh =>
    have a : m+2+k=m+1+(k+1) := by omega
    have b : m+2+k=m+(k+2) := by omega
    change xor (xor (echo (m+1) (echo (m+2+k) f) (t+1)) (echo (m+1) (echo (m+2+k) f) t))
      (echo m (echo (m+2+k) f) t) = _
    rw [a,jh,jh,←a,b,ih]
    let j := 2*m+2+k
    rw [show 2*(m+1)+(k+1)=j+1 by dsimp [j]; omega,
      show 2*m+(k+2)=j by dsimp [j]; omega,show 2*(m+2)+k=j+2 by dsimp [j]; omega]
    simp only [echo]
    -- Re-index the two companion recurrences before cancelling their common terms.
    simp [Bool.xor_left_comm,Bool.xor_comm]

theorem echo_double (d : Nat) (f : Nat→Bool) (t : Nat) :
    echo (2*d) f t=echo d (echo d f) t := by
  simpa [echo] using (product d 0 f t).symm

theorem power_echo (k : Nat) (f : Nat→Bool) (t : Nat) :
    echo (2^k) f t=xor (f (t+2^k)) (f t) := by
  induction k generalizing f t with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm,echo_double,ih,ih,ih,
      show t+2^k+2^k=t+2*2^k by omega]
    simp [Bool.xor_left_comm,Bool.xor_comm]

-- Algebraic Green identity. The input q is arbitrary and no boundary law is used.
def response (q : Nat → Field) : Nat → Nat → Field
  | 0, _, _ => false
  | 1, t, x => q t x
  | n+2, t, x => xor (xor (xor (response q (n+1) (t+1) x) (response q (n+1) t x))
      (response q n t x)) (xor (q t (x-(n+1:Nat))) (q t (x+(n+1:Nat))))

def integrate (q : Nat → Field) : Nat → Field
  | 0 => fun _ => false
  | t+1 => add (L (integrate q t)) (q t)

def boundary (u : Nat → Field) (d t : Nat) (x : Int) :=
  xor (u t (x-d)) (u t (x+d))

private theorem green_step (q : Nat → Field) (n t : Nat) (x : Int) :
    xor (xor (boundary (integrate q) (n+1) (t+1) x) (boundary (integrate q) (n+1) t x))
      (boundary (integrate q) n t x) =
      xor (boundary (integrate q) (n+2) t x) (xor (q t (x-(n+1:Nat))) (q t (x+(n+1:Nat)))) := by
  simp only [boundary,integrate,add,L,three,
    show x-(n+1:Nat)-1=x-(n+2:Nat) by omega,
    show x-(n+1:Nat)+1=x-n by omega,
    show x+(n+1:Nat)-1=x+n by omega,
    show x+(n+1:Nat)+1=x+(n+2:Nat) by omega]
  exact (by decide : ∀ a b c d e f u v : Bool,
    xor (xor (xor (xor (xor a (xor b c)) u) (xor (xor d (xor e f)) v)) (xor b e)) (xor c d) =
    xor (xor a f) (xor u v)) _ _ _ _ _ _ _ _

theorem green (q : Nat → Field) (d t : Nat) (x : Int) :
    echo d (fun s => integrate q s x) t =
      xor (boundary (integrate q) d t x) (response q d t x) := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => simp [boundary,echo,response]
  | one =>
    rw [echo,integrate]; simp [L,add,three,boundary,response,Bool.xor_left_comm,Bool.xor_comm]
  | more n ih jh =>
    rw [echo,jh,jh,ih,response]
    have e := green_step q n t x
    generalize boundary (integrate q) (n+1) (t+1) x=a at *
    generalize boundary (integrate q) (n+1) t x=b at *
    generalize boundary (integrate q) n t x=c at *
    generalize boundary (integrate q) (n+2) t x=d at *
    generalize xor (q t (x-(n+1:Nat))) (q t (x+(n+1:Nat)))=s at *
    generalize response q (n+1) (t+1) x=f; generalize response q (n+1) t x=g
    generalize response q n t x=h
    revert e
    exact (by decide : ∀ a b c d s f g h : Bool, xor (xor a b) c=xor d s →
      xor (xor (xor a f) (xor b g)) (xor c h)=xor d (xor (xor (xor f g) h) s)) _ _ _ _ _ _ _ _

theorem arbitrary_double (q : Nat → Field) (d t : Nat) (x : Int) :
    response q (2*d) t x = xor (echo d (fun s => response q d s x) t)
      (xor (response q d t (x-d)) (response q d t (x+d))) := by
  have s := green q (2*d) t x
  rw [echo_double] at s
  have f : echo d (fun j => integrate q j x) = fun j => xor (boundary (integrate q) d j x) (response q d j x) := by
    funext j; exact green q d j x
  rw [f,echo_add] at s
  unfold boundary at s
  rw [echo_add,green,green] at s
  simp only [boundary,show x-(d:Int)-d=x-((2*d:Nat):Int) by omega,
    show x+(d:Int)+d=x+((2*d:Nat):Int) by omega,sub_add_cancel,add_sub_cancel_right] at s
  generalize integrate q t (x-((2*d:Nat):Int))=a at s
  generalize integrate q t (x+((2*d:Nat):Int))=b at s
  generalize integrate q t x=c at s
  generalize response q d t (x-(d:Int))=l at *
  generalize response q d t (x+(d:Int))=r at *
  generalize response q (2*d) t x=v at *
  generalize echo d (fun s => response q d s x) t=u at *
  exact (by decide : ∀ a b c l r v u : Bool,
    xor (xor (xor (xor a c) l) (xor (xor c b) r)) u = xor (xor a b) v →
    v=xor u (xor l r)) _ _ _ _ _ _ _ s

theorem specialize (d t : Nat) (x : Int) : response Q d t x=bonds d t x := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,bonds,jh,ih]

theorem double_bonds (d t : Nat) (x : Int) :
    bonds (2*d) t x = xor (echo d (fun s => bonds d s x) t)
      (xor (bonds d t (x-d)) (bonds d t (x+d))) := by
  simpa only [specialize] using arbitrary_double Q d t x

theorem dyadic_bonds (k t : Nat) (x : Int) :
    bonds (2^(k+1)) t x = xor (xor (bonds (2^k) (t+2^k) x) (bonds (2^k) t x))
      (xor (bonds (2^k) t (x-(2^k:Nat))) (bonds (2^k) t (x+(2^k:Nat)))) := by
  rw [Nat.pow_succ,Nat.mul_comm,double_bonds,power_echo]

-- The unit-scale wave operator on spacetime signals.
def box (q : Nat → Field) (t : Nat) (x : Int) :=
  xor (xor (q (t+1) x) (q t x)) (xor (q t (x-1)) (q t (x+1)))

private theorem box_integrate (q : Nat → Field) : box (integrate q)=q := by
  funext t x
  simp only [box,integrate,add,L,three]
  exact (by decide : ∀ a b c z : Bool,xor (xor (xor (xor a (xor b c)) z) b) (xor a c)=z) _ _ _ _

private def op (d : Nat) (u : Nat → Field) (t : Nat) (x : Int) :=
  xor (echo d (fun s => u s x) t) (boundary u d t x)

private theorem echo_shift (d : Nat) (f : Nat → Bool) (t : Nat) :
    echo d (fun j => f (j+1)) t=echo d f (t+1) := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more d ih jh => simp only [echo,jh,ih]

private theorem commute (d : Nat) (u : Nat → Field) : box (op d u) = op d (box u) := by
  funext t x
  simp only [op,box,boundary,echo_add,
    show x-1-d=x-(d:Int)-1 by omega,show x-1+d=x+(d:Int)-1 by omega,
    show x+1-d=x-(d:Int)+1 by omega,show x+1+d=x+(d:Int)+1 by omega]
  rw [echo_shift d (fun s => u s x) t]
  generalize echo d (fun s => u s x) (t+1)=a
  generalize echo d (fun s => u s x) t=b
  generalize echo d (fun s => u s (x-1)) t=c
  generalize echo d (fun s => u s (x+1)) t=e
  generalize u (t+1) (x-(d:Int))=f
  generalize u (t+1) (x+(d:Int))=g
  generalize u t (x-(d:Int))=h
  generalize u t (x+(d:Int))=i
  generalize u t (x-(d:Int)-1)=j
  generalize u t (x-(d:Int)+1)=k
  generalize u t (x+(d:Int)-1)=l
  generalize u t (x+(d:Int)+1)=m
  simp only [Bool.xor_left_comm,Bool.xor_comm]

theorem fixed_width (q : Nat → Field) (d t : Nat) (x : Int) :
    box (response q d) t x = xor (echo d (fun j => q j x) t) (xor (q t (x-d)) (q t (x+d))) := by
  have r : response q d=op d (integrate q) := by
    funext t x
    rw [op,green]; simp [Bool.xor_comm,Bool.xor_left_comm]
  rw [r,commute,box_integrate]
  rfl

theorem dyadic_defect (k t : Nat) (x : Int) :
    box (bonds (2^k)) t x = xor (xor (Q (t+2^k) x) (Q t x))
      (xor (Q t (x-(2^k:Nat))) (Q t (x+(2^k:Nat)))) := by
  have r : response Q (2^k)=bonds (2^k) := by funext j y; exact specialize _ _ _
  rw [←r,fixed_width,power_echo]

end Rule30Submission.Scale
