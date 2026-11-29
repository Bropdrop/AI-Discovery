import Epoch

namespace Rule30Submission.EpochEther
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale
open Rule30Submission.NestTransfer Rule30Submission.MaskFlux Rule30Submission.MaskTower

private def pattern (a b : Nat) : Bool :=
  if a%2=0 then decide ((b+a/2)%4=0) else decide ((b+a/2)%4≠2)

/-- A travelling nonlinear ether, periodic in space by four and time by eight. -/
def ether (t : Nat) (x : Int) := pattern (t%8) (x%4).toNat

theorem update (t : Nat) (x : Int) :
    ether (t+1) x=rule (ether t (x-1)) (ether t x) (ether t (x+1)) := by
  unfold ether
  have a : (t+1)%8=((t%8)+1)%8 := by omega
  have b : (x-1)%4=(x%4-1)%4 := by omega
  have c : (x+1)%4=(x%4+1)%4 := by omega
  rw [a,b,c]
  generalize ha : t%8=u
  generalize hb : x%4=v
  have au : u<8 := by omega
  have av : 0≤v := by omega
  have bv : v<4 := by omega
  interval_cases u <;> interval_cases v <;> decide

def source (B s : Nat) (x : Int) := ether (B+s) x && ether (B+s) (x+1)

private theorem moved (f : Nat→Field) (A n t : Nat) (b x : Int) :
    response f n (A+t) (b+x)=response (fun s y=>f (A+s) (b+y)) n t x := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    simp only [response,jh,ih,add_assoc,←add_sub_assoc]

private theorem uniform (B t : Nat) (x : Int) : compress 3 (source B) t x=false := by
  have h:=Translated.cell_read 3 (source B) t x
  change compress 3 (source B) t x=response (source B) 8 (8*t) ((8:Int)*x) at h
  rw [h,show 8*t=8*t+0 by omega,show (8:Int)*x=8*x+0 by ring,moved]
  have eqn : (fun s y => source B (8*t+s) (8*x+y))=source (B%8) := by
    funext s y
    simp only [source,ether]
    rw [show (B+(8*t+s))%8=(B%8+s)%8 by omega,
        show (8*x+y)%4=y%4 by omega,show (8*x+y+1)%4=(y+1)%4 by omega]
  rw [eqn]
  generalize e : B%8=a
  have ha : a<8 := by omega
  interval_cases a <;> decide +kernel

private theorem blank (B k t : Nat) (x : Int) : compress (3+k) (source B) t x=false := by
  induction k generalizing t x with
  | zero => exact uniform B t x
  | succ k ih =>
    simp only [compress,effective,NestTransfer.block,L,three]
    change ∀ t x, compress (Nat.add 3 k) (source B) t x=false at ih
    simp only [ih,Bool.false_xor]

private theorem start_read (f : Nat→Field) (k : Nat) :
    response (mask f) (2^k) 0 0 =
      xor (compress k f 0 0) (xor (flux outR k f 0) (flux outL k f 0)) := by
  have a:=Translated.cell_read k (mask f) 0 0
  rw [MaskTower.tower] at a
  simpa [plus,add,mask,edge] using a.symm

private theorem stable (B k : Nat) : response (mask (source B)) (2^(3+k)) 0 0 =
    response (mask (source B)) (2^3) 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←ih,start_read,start_read,Nat.add_succ]
    rw [show (3+k).succ=3+(k+1) by omega,blank]; simp only [blank,flux,outR,outL,Nat.mul_zero,Int.natCast_zero,Int.mul_zero,
      Bool.false_xor]
    have b : ∀ t x, compress (Nat.add 3 k) (source B) t x=false := blank B k
    simp only [b,Bool.false_xor]; rfl

/-- All even-phase active local cones of dyadic radius at least eight vanish
    on this single genuine evolution. The underlying center is nonconstant. -/
theorem all_silent (B k : Nat) (even : B%2=0) :
    response (mask (source B)) (2^(3+k)) 0 0=false := by
  rw [stable]
  have eqn : source B=source (B%8) := by
    funext s y
    simp only [source,ether,show (B+s)%8=(B%8+s)%8 by omega]
  rw [eqn]
  generalize e : B%8=a
  have ha : a<8 := by omega
  have ae : a%2=0 := by omega
  interval_cases a <;> first | omega | decide +kernel

theorem active_field :
    ether 0 0=true ∧ ether 2 0=false ∧ source 0 1 0=true ∧
      (∀ t x, ether (t+8) x=ether t x) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro t x
  simp [ether]

end Rule30Submission.EpochEther
