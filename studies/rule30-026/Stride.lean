import Scale

namespace Rule30Submission.Stride
open Rule30Submission.Scale Rule30Submission.PeriodEcho Rule30Submission.SourceMemory Rule30Submission.Diamond

-- A step-width transfer valid for arbitrary forcing, with two explicitly shifted source terms.
theorem arbitrary (q : Nat → Field) (d k t : Nat) (x : Int) :
    response q (k+2*d) t x =
      xor (xor (echo d (fun s => response q (k+d) s x) t) (response q k t x))
        (xor (response q d t (x-(k+d:Nat))) (response q d t (x+(k+d:Nat)))) := by
  have mixed := Scale.product d k (fun j => integrate q j x) t
  rw [show d+k=k+d by omega,show 2*d+k=k+2*d by omega] at mixed
  have replace : echo (k+d) (fun j => integrate q j x) =
      fun j => xor (boundary (integrate q) (k+d) j x) (response q (k+d) j x) := by
    funext j; exact green q _ j x
  rw [replace,echo_add] at mixed
  unfold boundary at mixed
  rw [echo_add,green,green,green,green] at mixed
  simp only [boundary,
    show x-(k+d:Nat)-(d:Nat)=x-(k+2*d:Nat) by omega,
    show x+(k+d:Nat)+(d:Nat)=x+(k+2*d:Nat) by omega,
    show x-(k+d:Nat)+(d:Nat)=x-k by omega,
    show x+(k+d:Nat)-(d:Nat)=x+k by omega] at mixed
  generalize integrate q t (x-(k+2*d:Nat))=a at mixed
  generalize integrate q t (x+(k+2*d:Nat))=b at mixed
  generalize integrate q t (x-(k:Nat))=c at mixed
  generalize integrate q t (x+(k:Nat))=e at mixed
  generalize response q d t (x-(k+d:Nat))=l at *
  generalize response q d t (x+(k+d:Nat))=r at *
  generalize response q (k+2*d) t x=v at *
  generalize response q k t x=w at *
  generalize echo d (fun s => response q (k+d) s x) t=u at *
  revert mixed
  exact (by decide : ∀ a b c e l r v w u : Bool,
    xor (xor (xor (xor a c) l) (xor (xor e b) r)) u =
    xor (xor (xor a b) v) (xor (xor c e) w) →
    v=xor (xor u w) (xor l r)) _ _ _ _ _ _ _ _ _

theorem progression (m d t : Nat) (x : Int) :
    bonds ((m+2)*d) t x =
      xor (xor (echo d (fun s => bonds ((m+1)*d) s x) t) (bonds (m*d) t x))
        (xor (bonds d t (x-((m+1)*d:Nat))) (bonds d t (x+((m+1)*d:Nat)))) := by
  simpa only [Nat.add_mul,Nat.one_mul,specialize] using arbitrary Q d (m*d) t x

end Rule30Submission.Stride
