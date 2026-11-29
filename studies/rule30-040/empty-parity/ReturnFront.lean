import Ruliology.CellularAutomata.Rule30Realization
import Mathlib.Tactic

namespace Rule30Submission.EmptyReturnFront
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Row := Int → Bool

/-- Two wake bits, a black front at L, a white interval, and one eastern marker at R. -/
private structure Band (y : Row) (L R : Int) (b d e : Bool) : Prop where
  front : y L = true
  back : y (L-1) = b
  back₂ : y (L-2) = d
  blank : ∀ p, L < p → p < R → y p = false
  marker : y R = e

private theorem move {y : Row} {L R : Int} {b d e : Bool}
    (h : Band y L R b d e) (room : L + 4 ≤ R) :
    Band (evol y 1) (L+1) (R-1) (!b) (!d) e := by
  constructor
  · change rule (y (L+1-1)) (y (L+1)) (y (L+1+1)) = true
    rw [show L+1-1=L by omega, h.front, h.blank _ (by omega) (by omega),
      h.blank _ (by omega) (by omega)]; rfl
  · rw [show L+1-1=L by omega]; change rule (y (L-1)) (y L) (y (L+1)) = !b
    rw [h.back,h.front]; cases b <;> rfl
  · rw [show L+1-2=L-1 by omega]; change rule (y (L-1-1)) (y (L-1)) (y (L-1+1)) = !d
    rw [show L-1-1=L-2 by omega,show L-1+1=L by omega,h.back₂,h.back,h.front]
    cases d <;> cases b <;> rfl
  · intro p lo hi
    change rule (y (p-1)) (y p) (y (p+1)) = false
    rw [h.blank _ (by omega) (by omega), h.blank _ (by omega) (by omega),
        h.blank _ (by omega) (by omega)]; rfl
  · change rule (y (R-1-1)) (y (R-1)) (y (R-1+1)) = e
    rw [show R-1+1=R by omega, h.blank _ (by omega) (by omega),
      h.blank _ (by omega) (by omega),h.marker]; cases e <;> rfl

def oddBit (k : Nat) : Bool := decide (k % 2 = 1)

private theorem odd_succ (n : Nat) : oddBit (n+1) = !oddBit n := by
  by_cases h : n % 2 = 1
  · have : (n+1)%2 ≠ 1 := by omega
    simp [oddBit,h,this]
  · have : (n+1)%2 = 1 := by omega
    simp [oddBit,h,this]

private theorem launch (x : Row) (k : Nat)
    (hole : x (-(k:Int)-1) = false) (solid : ∀ p : Int, -(k:Int) ≤ p → p ≤ k+1 → x p = true) :
    Band (evol x 1) (-k) (k+2) (!(x (-(k:Int)-2)))
      (xor (x (-(k:Int)-3)) (x (-(k:Int)-2))) (!(x ((k:Int)+2) || x ((k:Int)+3))) := by
  constructor
  · change rule (x (-(k:Int)-1)) (x (-(k:Int))) (x (-(k:Int)+1)) = true
    rw [hole,solid _ (by omega) (by omega)]; rfl
  · change rule (x (-(k:Int)-1-1)) (x (-(k:Int)-1)) (x (-(k:Int)-1+1)) = _
    rw [show -(k:Int)-1-1= -(k:Int)-2 by omega, hole,solid (-(k:Int)-1+1) (by omega) (by omega)]
    cases x (-(k:Int)-2) <;> rfl
  · change rule (x (-(k:Int)-2-1)) (x (-(k:Int)-2)) (x (-(k:Int)-2+1)) = _
    rw [show -(k:Int)-2-1= -(k:Int)-3 by omega,show -(k:Int)-2+1= -(k:Int)-1 by omega,hole]
    simp [rule]
  · intro p lo hi
    change rule (x (p-1)) (x p) (x (p+1)) = false
    rw [solid _ (by omega) (by omega),solid _ (by omega) (by omega)]; rfl
  · change rule (x ((k:Int)+2-1)) (x ((k:Int)+2)) (x ((k:Int)+2+1)) = _
    rw [solid _ (by omega) (by omega),show (k:Int)+2+1=(k:Int)+3 by omega]
    cases x ((k:Int)+2) <;> cases x ((k:Int)+3) <;> rfl

private theorem flight (x : Row) (k : Nat) (hole : x (-(k:Int)-1) = false)
    (solid : ∀ p : Int, -(k:Int) ≤ p → p ≤ k+1 → x p = true) (n : Nat) (bound : n ≤ k) :
    Band (evol x (n+1)) (-(k:Int)+n) ((k:Int)+2-n)
      (xor (!(x (-(k:Int)-2))) (oddBit n)) (xor (xor (x (-(k:Int)-3)) (x (-(k:Int)-2))) (oddBit n))
      (!(x ((k:Int)+2) || x ((k:Int)+3))) := by
  induction n with
  | zero => simpa [oddBit] using launch x k hole solid
  | succ n ih =>
    have m := move (ih (by omega)) (by omega)
    have flip (v : Bool) : xor v (oddBit (n+1)) = !(xor v (oddBit n)) := by
      rw [odd_succ]; cases v <;> cases oddBit n <;> rfl
    rw [flip,flip]
    convert m using 1 <;> first | rfl | omega

theorem restart (a : Nat) : ∀ t p, evol (cell a) t p = cell (a+t) p := by
  intro t
  induction t with
  | zero => simp [evol]
  | succ t ih => intro p; rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

/-- For a gap g=k+1 the inner sites stay white until the returning front. At the
return, positions -2, -1, 0, 1, 2 are determined by the displayed launch bits. -/
theorem return_profile (x : Row) (k : Nat) (hole : x (-(k:Int)-1) = false)
    (solid : ∀ p : Int, -(k:Int) ≤ p → p ≤ k+1 → x p = true) :
    (∀ n < k, evol x (n+1) 0 = false) ∧
    evol x (k+1) (-2) = xor (xor (x (-(k:Int)-3)) (x (-(k:Int)-2))) (oddBit k) ∧
    evol x (k+1) (-1) = xor (!(x (-(k:Int)-2))) (oddBit k) ∧
    evol x (k+1) 0 = true ∧ evol x (k+1) 1 = false ∧
    evol x (k+1) 2 = !(x ((k:Int)+2) || x ((k:Int)+3)) := by
  have h := flight x k hole solid k (by omega)
  rw [show -(k:Int)+k=0 by omega,show (k:Int)+2-k=2 by omega] at h
  refine ⟨fun n hn => (flight x k hole solid n (by omega)).blank 0 (by omega) (by omega),
    h.back₂,h.back,h.front,h.blank 1 (by decide) (by decide),h.marker⟩

/-- Both fringes contribute. After fixing the west gate, the next-next center
is the free outer western bit XOR the complement of the eastern terminal OR. -/
theorem return_readout (x : Row) (k : Nat) (hole : x (-(k:Int)-1) = false)
    (solid : ∀ p : Int, -(k:Int) ≤ p → p ≤ k+1 → x p = true)
    (gate : x (-(k:Int)-2) = oddBit k) :
    evol x (k+1) (-2) = x (-(k:Int)-3) ∧ evol x (k+2) 0 = false ∧
    evol x (k+3) 0 = xor (x (-(k:Int)-3)) (!(x ((k:Int)+2) || x ((k:Int)+3))) := by
  obtain ⟨_,hw,hl,hc,hr,hs⟩ := return_profile x k hole solid
  rw [gate] at hw hl
  have zero (q : Bool) : xor (!q) q = true := by cases q <;> rfl
  have cancel (v q : Bool) : xor (xor v q) q = v := by cases v <;> cases q <;> rfl
  rw [zero] at hl
  rw [cancel] at hw
  have n : evol x (k+2) 0 = false := by
    change rule (evol x (k+1) (-1)) (evol x (k+1) 0) (evol x (k+1) 1) = false
    rw [hl,hc,hr]; rfl
  refine ⟨hw,n,?_⟩
  change rule (rule (evol x (k+1) (-2)) (evol x (k+1) (-1)) (evol x (k+1) 0))
    (evol x (k+2) 0) (rule (evol x (k+1) 0) (evol x (k+1) 1) (evol x (k+1) 2)) = _
  rw [hw,hl,hc,hr,hs,n]
  cases x (-(k:Int)-3) <;> cases x ((k:Int)+2) <;> cases x ((k:Int)+3) <;> rfl

/-- Finite-support controls, one for every choice of both exterior readings. -/
def seedWith (k : Nat) (west east : Bool) (p : Int) : Bool :=
  if p = -(k:Int)-3 then west else if p = -(k:Int)-2 then oddBit k else
  if p = (k:Int)+2 then east else decide (-(k:Int) ≤ p ∧ p ≤ k+1)

theorem free_exterior (k : Nat) (west east : Bool) :
    let x := seedWith k west east
    (∀ p : Int, p < -(k:Int)-3 ∨ (k:Int)+2 < p → x p = false) ∧
    (∀ n < k, evol x (n+1) 0 = false) ∧ evol x (k+1) 0 = true ∧
    evol x (k+1) 1 = false ∧ evol x (k+1) 2 = !east ∧
    evol x (k+2) 0 = false ∧ evol x (k+3) 0 = xor west (!east) := by
  dsimp only
  let x := seedWith k west east
  have hole : x (-(k:Int)-1) = false := by simp [x,seedWith,show -(k:Int)-1 ≠ (k:Int)+2 by omega]
  have solid (p : Int) (lo : -(k:Int) ≤ p) (hi : p ≤ k+1) : x p = true := by
    simp [x,seedWith,show p ≠ -(k:Int)-3 by omega,show p ≠ -(k:Int)-2 by omega,show p ≠ (k:Int)+2 by omega,lo,hi]
  have gate : x (-(k:Int)-2) = oddBit k := by simp [x,seedWith]
  have w : x (-(k:Int)-3) = west := by simp [x,seedWith]
  have e₁ : x ((k:Int)+2) = east := by
    simp [x,seedWith,show (k:Int)+2 ≠ -(k:Int)-3 by omega,show (k:Int)+2 ≠ -(k:Int)-2 by omega]
  have e₂ : x ((k:Int)+3) = false := by
    simp [x,seedWith,show (k:Int)+3 ≠ -(k:Int)-3 by omega,show (k:Int)+3 ≠ -(k:Int)-2 by omega]
  obtain ⟨blank,_,_,hc,hr,hs⟩ := return_profile x k hole solid
  obtain ⟨_,hn,hout⟩ := return_readout x k hole solid gate
  rw [e₁,e₂,Bool.or_false] at hs hout
  rw [w] at hout
  refine ⟨?_,blank,hc,hr,hs,hn,hout⟩
  intro p hp
  simp [seedWith,show p ≠ -(k:Int)-3 by omega,show p ≠ -(k:Int)-2 by omega,show p ≠ (k:Int)+2 by omega]
  omega

end Rule30Submission.EmptyReturnFront
