import RayAction
import Live21
namespace Rule30Submission.Region
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.RayAction
open Rule30Submission.EastFold Rule30Submission.MovingPoly Rule30Submission.Diamond

theorem linear (q v : Nat → Field) (d t : Nat) (x : Int) :
    response (fun a => add (q a) (v a)) d t x=xor (response q d t x) (response v d t x) := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    simp only [response,jh,ih,add]
    generalize response q (n+1) (t+1) x=a; generalize response v (n+1) (t+1) x=b
    generalize response q (n+1) t x=c; generalize response v (n+1) t x=e
    generalize response q n t x=f; generalize response v n t x=g
    generalize q t (x-↑(n+1))=h; generalize v t (x-↑(n+1))=i
    generalize q t (x+↑(n+1))=j; generalize v t (x+↑(n+1))=k
    exact (by decide : ∀ a b c e f g h i j k : Bool,
      xor (xor (xor (xor a b) (xor c e)) (xor f g)) (xor (xor h i) (xor j k)) =
        xor (xor (xor (xor a c) f) (xor h j)) (xor (xor (xor b e) g) (xor i k))) _ _ _ _ _ _ _ _ _ _

def reflect (q : Nat → Field) (t : Nat) : Field := fun x => q t (-x)

theorem reflection (q : Nat → Field) (d t : Nat) (x : Int) :
    response (reflect q) d t x=response q d t (-x) := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    simp only [response,ih,jh,reflect,show -(x-(n+1:Nat))= -x+(n+1:Nat) by omega,
      show -(x+(n+1:Nat))= -x-(n+1:Nat) by omega]
    rw [Bool.xor_comm (q t (-x+↑(n+1)))]

def western (h t : Nat) := Q t ((h:Int)-t)
def pairInput (h : Nat) (t : Nat) := add (ray h (eastern h) t) (reflect (ray h (western h)) t)

theorem pair_read (k d : Nat) (wide : k+1<d) :
    response (pairInput (19+k)) d (18+d) 0 =
      xor (action k (eastern (19+k)) (18+d)) (action k (western (19+k)) (18+d)) := by
  unfold pairInput
  rw [linear,reflection,Int.neg_zero,←actual_layer k d wide]
  congr 1
  have e := ray_mask (19+k) (western (19+k)) k (d-k-1) (18+d) (by omega) (by omega)
  rwa [show d-k-1+k+1=d by omega] at e

-- Delete just one real ray, keeping every other source. No period is assumed.
def rest (t : Nat) := add (Q t) (ray 21 (eastern 21) t)
theorem rest_site (t : Nat) (x : Int) :
    rest t x=(if x=(t:Int)-21 then false else Q t x) := by
  change xor (Q t x) (decide (x=(t:Int)-21) && Q t ((t:Int)-21))=_
  by_cases h : x=(t:Int)-21
  · rw [decide_eq_true h,Bool.true_and,ite_eq_left h,h,Bool.xor_self]
  · rw [decide_eq_false h,Bool.false_and,Bool.xor_false,ite_eq_right h]


theorem live_ray (d : Nat) (large : 256≤d) (phase : 256∣d) :
    readRay 21 (eastern 21) d (18+d)=true := by
  have h := actual_layer 2 d (by omega)
  change readRay 21 (eastern 21) d (18+d)=action (3*2^0-1) (eastern 21) (18+d) at h
  rw [shifted_read] at h
  exact h.trans (Rule30Submission.Live21.live d phase)

theorem residual (d : Nat) (large : 256≤d) (phase : 256∣d) :
    response rest d (18+d) 0= ! (bonds d (18+d) 0) := by
  unfold rest
  rw [linear,show response (ray 21 (eastern 21)) d (18+d) 0=true from live_ray _ large phase]
  have eqn (n t : Nat) : response Q n t 0=bonds n t 0 := by
    induction n using Nat.twoStepInduction generalizing t with
    | zero => rfl
    | one => rfl
    | more j ih jh => simp only [response,bonds,ih,jh]
  rw [eqn]; simp

end Rule30Submission.Region
