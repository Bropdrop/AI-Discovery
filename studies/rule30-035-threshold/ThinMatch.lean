import R034
import Mathlib.Data.Nat.Sqrt

namespace Rule30Submission.ThinMatch
open Ruliology.CellularAutomata Rule30Jen

/-- A mark at n means n+1 is a perfect square. -/
def pulse (n : Nat) := decide ((n+1).sqrt^2=n+1)
private theorem mark (n : Nat) : pulse n=true ↔ ∃ s : Nat,s^2=n+1 := by
  rw [pulse,decide_eq_true_eq]
  exact ⟨fun e=>⟨_,e⟩,by rintro ⟨s,h⟩; rw [←h,Nat.sqrt_eq']⟩

private theorem root_lt {a b : Nat} (h : a^2<b^2) : a<b := by
  by_contra! le
  exact (not_le_of_gt h) (Nat.pow_le_pow_left le _)

private theorem no_next (n : Nat) (on : pulse n=true) : pulse (n+1)=false := by
  obtain ⟨s,eq⟩:=(mark n).mp on
  by_contra! next
  obtain ⟨z,zz⟩:=(mark (n+1)).mp ((by decide : ∀ b : Bool,b≠false → b=true) _ next)
  have hi:=root_lt (by omega : s^2<z^2)
  have low:=Nat.pow_le_pow_left hi 2
  nlinarith

/-- A repeated block cannot contain two consecutive marks of the later
copy: their gap identifies the first mark's square root uniquely. -/
theorem square_bound (a b L : Nat) (ab : a<b) (same : ∀ j<L,pulse (a+j)=pulse (b+j)) :
    L≤4*(b+1).sqrt+4 := by
  by_contra! long
  let q:=(b+1).sqrt
  let i:=(q+1)^2-(b+1)
  let j:=(q+2)^2-(b+1)
  have floor_ : q^2≤b+1:=Nat.sqrt_le' _
  have ceil_ : b+1<(q+1)^2:=Nat.lt_succ_sqrt' _
  have wide : (q+1)^2<(q+2)^2 := by nlinarith
  have hi : b+i+1=(q+1)^2 := by dsimp only [i]; omega
  have hj : b+j+1=(q+2)^2 := by dsimp only [j]; omega
  have before : i<j := by omega
  have inside : j<L := by change 4*q+4<L at long; nlinarith
  obtain ⟨s,hs⟩:=(mark _).mp ((same i (by omega)).trans ((mark _).mpr ⟨q+1,hi.symm⟩))
  obtain ⟨t,ht⟩:=(mark _).mp ((same j inside).trans ((mark _).mpr ⟨q+2,hj.symm⟩))
  have order:=root_lt (by omega : s^2<t^2)
  have succ_ : t=s+1 := by
    by_contra! skipped
    have ls : s^2<(s+1)^2 := by nlinarith
    have lt : (s+1)^2<t^2 := by
      have cap:=Nat.pow_le_pow_left (show s+2≤t by omega) 2
      nlinarith
    let p:=(s+1)^2-(a+1)
    have hp : a+p+1=(s+1)^2 := by dsimp only [p]; omega
    have bounds : i<p ∧ p<j := by omega
    have later := (same p (by omega)).symm.trans ((mark _).mpr ⟨s+1,hp.symm⟩)
    obtain ⟨u,hu⟩:=(mark _).mp later
    have low:=root_lt (by omega : (q+1)^2<u^2)
    have high:=root_lt (by omega : u^2<(q+2)^2)
    omega
  rw [succ_] at ht
  have sameRoot : s=q+1 := by nlinarith
  rw [sameRoot] at hs
  omega

/-- The common center is black at even ticks. White phases carry the sparse
square marks; black phases expose only the center through the OR mask. -/
def center (t : Nat) := decide (t%2=0)
def masked (t : Nat) := if t%2=0 then true else pulse (t/2)

/-- Both starts on the same phase. The length estimate applies without
any lower bound on a,b. -/
theorem aligned_bound (a b L : Nat) (ab : a<b) (phase : a%2=b%2)
    (same : ∀ j<L,masked (a+j)=masked (b+j)) :
    L/2≤4*(b/2+1).sqrt+4 := by
  apply square_bound (a/2) (b/2) (L/2) (by omega)
  intro j inside
  let d:=if a%2=0 then 1 else 0
  have fix (x : Nat) (hz : x%2=a%2) :
      masked (x+(2*j+d))=pulse (x/2+j) := by
    have odd : ¬(x+(2*j+d))%2=0 := by dsimp [d]; split <;> omega
    have half_ : (x+(2*j+d))/2=x/2+j := by dsimp [d]; split <;> omega
    simp only [masked,ite_eq_right odd,half_]
  have eq:=same (2*j+d) (by dsimp [d]; split <;> omega)
  rwa [fix a rfl,fix b phase.symm] at eq

private theorem small (D b L : Nat) (late : 2*(17*D+2)^2≤b)
    (bound : L/2≤4*(b/2+1).sqrt+4) : D*L<b := by
  let q:=(b/2+1).sqrt
  have big : 17*D+2≤q:=Nat.le_sqrt'.mpr (by omega)
  have cap : q^2≤b/2+1:=Nat.sqrt_le' _
  have e : L≤8*q+9 := by change L/2≤4*q+4 at bound; omega
  have top:=Nat.mul_le_mul_right D e
  have base:=Nat.mul_le_mul_right q big
  have mid:=Nat.mul_le_mul_left D (show 1≤q by omega)
  have room : 2*q^2 ≤ b+2 := by omega
  nlinarith

/-- No positive linear lower bound on repeated *past* lengths holds for
this stream. This is the orientation of a temporal fork at ages a,b. -/
theorem past_sublinear (D : Nat) :
    ∃ B : Nat,∀ a b L : Nat,B≤b → a<b → a%2=b%2 → L≤a →
      (∀ j<L,masked (a-L+j)=masked (b-L+j)) → D*L<b := by
  refine ⟨2*(17*D+2)^2,?_⟩
  intro a b L late ab phase fits copy
  have bound:=aligned_bound (a-L) (b-L) L (by omega) (by omega) copy
  have mono:=Nat.sqrt_le_sqrt (show (b-L)/2+1≤b/2+1 by omega)
  exact small D b L late (by omega)

/-- Perpetual agreement of any two aligned tails would violate the finite bound. -/
theorem aperiodic : ¬ ∃ T P : Nat,0<P ∧ ∀ t≥T,masked (t+P)=masked t := by
  rintro ⟨T,P,pos,per⟩
  let b:=T+2*P
  let L:=2*(4*(b/2+1).sqrt+5)
  have copy (j : Nat) : masked (T+j)=masked (b+j) := by
    rw [show b+j=T+j+P+P by dsimp [b]; omega,per _ (by omega),per _ (by omega)]
  have bound:=aligned_bound T b L (by dsimp [b]; omega) (by dsimp [b]; omega) (fun j _=>copy j)
  dsimp [L] at bound
  omega

/-- Full forward Rule 30 dynamics for every x≤1 with the right boundary
at x=2 externally driven. There is no imposed evolution law at that boundary. -/
def WesternDrive (w : Nat→Bool) := ∃ u : Nat→Int→Bool,
  (∀ t x,x≤1 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) ∧
  (∀ t,u t 0=center t) ∧ ∀ n,u (2*n+1) 1=w n

private theorem cEven (n : Nat) : center (2*n)=true := by simp [center]
private theorem cOdd (n : Nat) : center (2*n+1)=false := by simp [center]

private def right (w : Nat→Bool) (t : Nat) :=
  if t%2=1 then w (t/2) else if t=0 then false else w (t/2-1)
private def driver (w : Nat→Bool) (t : Nat) := if t%2=0 then !w (t/2) else false

private theorem twice (w : Nat→Bool) (n : Nat) :
    right w (2*n)=(if n=0 then false else w (n-1)) ∧ right w (2*n+1)=w n ∧
    driver w (2*n)= !w n ∧ driver w (2*n+1)=false := by
  simp [right,driver,show (2*n+1)/2=n by omega]

private theorem rd_step (w : Nat→Bool) (sep : ∀ n,w n=true → w (n+1)=false)
    (t : Nat) : right w (t+1)=rule (center t) (right w t) (driver w t) := by
  let n:=t/2
  by_cases ev : t%2=0
  · have tick : t=2*n := by dsimp [n]; omega
    rw [tick,(twice w n).2.1,(twice w n).1,(twice w n).2.2.1,cEven]
    cases hn:w n with
    | false => simp [rule]
    | true =>
      suffices h : (if n=0 then false else w (n-1))=false by rw [h]; rfl
      by_cases zero : n=0
      · simp [zero]
      · rw [ite_eq_right zero]
        cases prior:w (n-1) with
        | false => rfl
        | true =>
          have no:=sep (n-1) prior
          rw [show n-1+1=n by omega,hn] at no
          contradiction
  · have tick : t=2*n+1 := by dsimp [n]; omega
    rw [tick,show 2*n+1+1=2*(n+1) by omega,(twice w (n+1)).1,
      (twice w n).2.1,(twice w n).2.2.2,cOdd]
    simp [rule]

/-- A pair of temporal traces extends uniquely west by left-permutivity.
Here the traces enumerate x=1,0,-1,... in that order. -/
private def west (w : Nat→Bool) : Nat → Nat → Bool
  | 0,t => right w t
  | 1,t => center t
  | k+2,t => xor (west w (k+1) (t+1)) (west w (k+1) t || west w k t)

private def field (w : Nat→Bool) (t : Nat) (x : Int) :=
  if 1<x then driver w t else west w (1-x).toNat t

/-- Exact classification of the visible white-phase symbols with this
single driven eastern boundary. The adjacent-ones restriction is nonlinear. -/
theorem western_iff (w : Nat→Bool) : WesternDrive w ↔ ∀ n,w n=true → w (n+1)=false := by
  constructor
  · rintro ⟨u,dyn,c,white⟩ n on
    have at1 (t : Nat) : u (t+1) 1=rule (center t) (u t 1) (u t 2) := by
      simpa [c] using dyn t 1 (by decide)
    have e:=at1 (2*n+1)
    rw [cOdd,white,on] at e
    have next : u (2*(n+1)) 1=true := by
      rw [show 2*(n+1)=2*n+1+1 by omega,e];rfl
    have a:=at1 (2*(n+1))
    rw [white,cEven,next] at a
    exact a
  · intro sep
    refine ⟨field w,?_,?_,?_⟩
    · intro t x bound
      rcases lt_or_eq_of_le bound with before|rfl
      · let n:=(-x).toNat
        simp only [field,ite_eq_right (by omega : ¬1<x),ite_eq_right (by omega : ¬1<x-1),
          ite_eq_right (by omega : ¬1<x+1),show (1-x).toNat=n+1 by dsimp [n]; omega,
          show (1-(x-1)).toNat=n+2 by dsimp [n]; omega,
          show (1-(x+1)).toNat=n by dsimp [n]; omega]
        rw [west,rule]
        exact (by decide : ∀ a b : Bool,a=xor (xor a b) b) _ _
      · simpa [field,west] using rd_step w sep t
    · intro t; rfl
    · intro n
      change right w (2*n+1)=w n
      exact (twice w n).2.1

/-- The displayed sublinear-match mask satisfies the entire westward
evolution, including the nonlinear equation for its first eastern neighbor. -/
theorem driven_control : ∃ u : Nat→Int→Bool,
    (∀ t x,x≤1 → u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))) ∧
    (∀ t,u t 0=center t) ∧ ∀ t,(u t 0 || u t 1)=masked t := by
  obtain ⟨u,dyn,c,on⟩:=(western_iff pulse).mpr no_next
  refine ⟨u,dyn,c,?_⟩
  intro t
  rw [c]
  by_cases ev : t%2=0
  · simp [center,masked,ev]
  · let n:=t/2
    have tick : t=2*n+1 := by dsimp [n]; omega
    rw [tick,cOdd,on,masked,ite_eq_right (by omega : ¬(2*n+1)%2=0),
      show (2*n+1)/2=n by omega]
    rfl

end Rule30Submission.ThinMatch
