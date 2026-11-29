import East
import EastRead

namespace Rule30Submission.Collective
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Blocks Rule30Submission.Filter
open Rule30Submission.East

theorem eastern_signature (b k P n : Nat) (hb : 0<b) (hp : 0<P) (fit : b+P≤2^k) :
    extract (2*(2^k)) (2*P) (eastTrace (2*b)) n=lag 1 g n :=
  EastRead.read_signature _ b k P n hb hp fit (fun m => coarse_trace b m hb)

-- The remaining field evolves with the original quadratic sources at all other sites.
def others (B n : Nat) := add (net B n) (field B n)

theorem others_step (B n : Nat) (x : Int) :
    others B (n+1) x=xor (L (others B n) x)
      (if x=((B+n:Nat):Int)-1 then false else Q (B+n) x) := by
  have lin (z y : Field) : L (add z y)=add (L z) (L y) := by
    funext j; simp [L,three,add,Bool.xor_left_comm,Bool.xor_comm]
  simp only [others,net,field,lin,add,source]
  by_cases h : x=((B+n:Nat):Int)-1
  · simp only [ite_eq_left h,decide_eq_true h,Bool.true_and]
    simp [Bool.xor_left_comm,Bool.xor_comm]
  · simp only [ite_eq_right h,decide_eq_false h,Bool.false_and,Bool.xor_false]
    simp [Bool.xor_left_comm,Bool.xor_comm]

theorem other_read (b k P n : Nat) (hb : 0<b) (hp : 0<P) (fit : b+P≤2^k) :
    extract (2*(2^k)) (2*P) (startAt (2*b) (fun m => others (2*b) m 0)) n =
    extract (2*(2^k)) (2*P) center n := by
  let B := 2*b
  let q := 2*(2^k)
  have e (t : Nat) : startAt B (fun m => others B m 0) t=xor (future B t) (eastTrace B t) := by
    unfold future eastTrace startAt
    split <;> rfl
  have f : extract q (2*P) (startAt B (fun m => others B m 0)) n =
      xor (extract q (2*P) (future B) n) (extract q (2*P) (eastTrace B) n) := by
    simp only [extract,lag,phase,e]
    exact (by decide : ∀ a b c d e f g h : Bool, xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g h)) = xor (xor (xor a c) (xor e g)) (xor (xor b d) (xor f h))) _ _ _ _ _ _ _ _
  obtain ⟨a,ha⟩ : ∃ a, b=a+1 := ⟨b-1,by omega⟩
  have width : 2*a+1+2*P≤2^(k+1) := by rw [Nat.pow_succ]; omega
  have actual := actual_filter a (k+1) (2*P) n (by omega) width
  rw [show 2^(k+1)=q by dsimp [q]; rw [Nat.pow_succ,Nat.mul_comm],
      show 2*a+2=B by dsimp [B]; omega] at actual
  rw [f,eastern_signature b k P n hb hp fit,actual,Bool.xor_comm]

end Rule30Submission.Collective
