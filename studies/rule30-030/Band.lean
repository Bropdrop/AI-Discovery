import CutTile

namespace Rule30Submission.Band
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.MovingEval
open Rule30Submission.TileCore Rule30Submission.TileBoundary Rule30Submission.CutTile

private theorem index_one (k : Nat) : (fib (k+1)).coeff 1 =
    if 2∣k+1 then (if (k+1)/2%3=0 then 0 else 1) else 0 := by
  exact NestCoeff.slice 1 k

/-- At every odd multiple of three the two adjoining columns of the second
    coarse epoch carry exactly the two facing coefficients. -/
theorem weights (k : Nat) : state (6*k+1,1)=(0,1) ∧
    state (6*k+2,1)=(1,0) ∧ (state (6*k+3,1)).1=0 := by
  have a : (fib (6*k+1)).coeff 1=0 := by
    rw [index_one,ite_eq_right (by omega)]
  have b : (fib (6*k+2)).coeff 1=1 := by
    rw [show 6*k+2=6*k+1+1 by omega,index_one,ite_eq_left (by omega),ite_eq_right (by omega)]
  have c : (fib (6*k+3)).coeff 1=0 := by
    rw [show 6*k+3=6*k+2+1 by omega,index_one,ite_eq_right (by omega)]
  exact ⟨Prod.ext a b,Prod.ext b c,c⟩

def base (east : Bool) (d : Nat) : Int := if east then d else -(d:Int)

noncomputable def side (A r k : Nat) (east : Bool) : F :=
  let n:=6*k+1
  let g:=masked A east (base east (2^r*(n+2)))
  dot (state (n,1)) (tile g r (n,1)) + dot (state (n+1,1)) (tile g r (n+1,1))

/-- There are no filtered column histories left after the two weighted tiles
    have been added. The two orientations use the very same singleton. -/
theorem side_eq (A r k : Nat) (east : Bool) :
    let p : Nat := 2^r
    let n := 6*k+1
    let R : Int := (p: Int)*(n+1:Nat)
    let u := grid A east (base east (p*(n+2)))
    side A r k east = u p (R-1)+taps r u p R+u p R+u (p+p) R+u p (R+p) := by
  dsimp only
  let n:=6*k+1
  let p : Nat :=2^r
  let b := base east (p*(n+2))
  let R : Int := (p: Int)*(n+1:Nat)
  let u := grid A east b
  have cut := actual_core A r n 1 east
  change tile (masked A east b) r (n,1)=(0,face r u (p*1) ((p:Int)*n+p)) at cut
  have a : (p:Int)*n+p=R := by dsimp [R]; ring
  rw [Nat.mul_one,a] at cut
  have spec (x : Int) : |pos east b x|=|(p: Int)*(n+2:Nat)-x| := by
    cases east <;> simp only [b,base,Bool.false_eq_true,ite_false,ite_true,pos,Nat.cast_mul]
    · rw [show -((p:Int)*↑(n+2))+x = -((p:Int)*↑(n+2)-x) by ring,abs_neg]
  have v : (p:Int)*(n+2:Nat)=R+p := by dsimp [R]; ring
  have full := actual_interior A east b r (n+1) 1
  have start : |pos east b (p*(n+1):Nat)|≤(p*1:Nat) := by
    rw [spec,v,Nat.cast_mul,Nat.mul_one]; change |R+p-R|≤(p:Int); rw [show R+(p:Int)-R=p by ring,abs_of_nonneg (by positivity)]
  have finish : |pos east b ((p*(n+1):Nat)+(p:Int)-1)|≤(p*1:Nat) := by
    rw [spec,v,Nat.cast_mul,Nat.mul_one]; change |R+p-(R+p-1)|≤(p:Int)
    have hp : 0<p := Nat.two_pow_pos r
    rw [show R+(p:Int)-(R+p-1)=1 by ring,abs_one]; omega
  specialize full start finish
  change tile (masked A east b) r (n+1,1)=summary r u (p*1) R at full
  rw [Nat.mul_one] at full
  have w:=weights k
  change dot (state (n,1)) _+dot (state (n+1,1)) _=_
  rw [w.1,w.2.1,cut,full]
  simp only [dot,zero_mul,one_mul,zero_add,add_zero,face,summary]
  change _ = u p (R-1)+taps r u p R+u p R+u (p+p) R+u p (R+p)
  dsimp only [p]
  ring_nf
  simp only [show (2:F)=0 by decide,mul_zero,add_zero,zero_add]

/-- The sum of the two orientations samples only the reflected cell pair. -/
def mirror (t : Nat) (h : Int) := bit (cell t h)+bit (cell t (-h))

def diagonal : Nat → Nat → Int → F
  | 0,_,_ => 0
  | r+1,T,h => diagonal r T h+mirror T h+mirror (T+2^r) (h+2^r)

private theorem grid_pair (A d t : Nat) (x : Int) :
    grid A false (base false d) t x+grid A true (base true d) t x =
      mirror (A+t) ((d:Int)-x) := by
  simp only [grid,base,pos,Bool.false_eq_true,ite_false,ite_true,mirror]
  rw [show -(d:Int)+x= -((d:Int)-x) by omega,add_comm]

private theorem tap_pair (r A d t : Nat) (R : Int) :
    taps r (grid A false (base false d)) t R+taps r (grid A true (base true d)) t R =
      diagonal r (A+t) ((d:Int)-R) := by
  induction r with
  | zero => simp [taps,diagonal]
  | succ r ih =>
    simp only [taps,diagonal]
    rw [show (d:Int)-R+2^r=(d:Int)-(R-2^r) by ring,Nat.add_assoc,
      ←grid_pair A d t R,←grid_pair A d (t+2^r) (R-2^r),←ih]; ac_rfl

/-- The complete pair of side readouts in elapsed ages [p,2p) takes only
    r moving reflected samples and three reflected endpoint samples. -/
theorem sparse (A r k : Nat) :
    let p : Nat :=2^r
    let T:=A+p
    side A r k false + side A r k true =
      mirror T (p+1:Nat)+diagonal r T p+mirror T p+mirror (T+p) p := by
  dsimp only
  let p : Nat := 2^r
  let n := 6*k+1
  let d := p*(n+2)
  let R : Int := (p:Int)*(n+1:Nat)
  have h : (d:Int)-R=(p:Int) := by dsimp [d,R]; ring
  have z (t : Nat) : mirror t 0=0 := by simp [mirror,CharTwo.add_self_eq_zero]
  have i := side_eq A r k false
  have j := side_eq A r k true
  dsimp only at i j
  rw [i,j]
  change _ = mirror (A+p) (p+1:Nat)+diagonal r (A+p) p+mirror (A+p) p+mirror (A+p+p) p
  have mx (t : Nat) (x : Int) := grid_pair A d t x
  let W:=grid A false (base false d)
  let E:=grid A true (base true d)
  calc
    _ = (W p (R-1)+E p (R-1)) + (taps r W p R+taps r E p R) +
        (W p R+E p R) + (W (p+p) R+E (p+p) R) + (W p (R+p)+E p (R+p)) := by
          dsimp only [W,E,d,p,n,R]; ac_rfl
    _ = _ := by
      dsimp only [W,E]
      rw [mx,mx,mx,mx,tap_pair,h,show (d:Int)-(R-1)=↑(p+1:Nat) by omega,
        show (d:Int)-(R+p)=0 by omega,z,add_zero,Nat.add_assoc]

end Rule30Submission.Band
