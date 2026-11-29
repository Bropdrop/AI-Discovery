import StripWeighted
import StripClock

namespace Rule30Submission.StripVertex
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.Sieve
open Rule30Submission.TileTransfer Rule30Submission.TileBoundary Rule30Submission.MovingEval
open Rule30Submission.Strip Rule30Submission.StripWeighted Rule30Submission.SourceMemory

def track (A : Nat) (x : Int) : Grid := fun t _=>bit (cell (A+t) x)
def bond (A : Nat) : Grid := fun t _=>bit (Q (A+t) 0)

private theorem same (r : Nat) (u v : Grid) (t : Nat) (x y : Int)
    (eqv : ∀ s, u s x=v s y) :
    TileBoundary.run r u t x=TileBoundary.run r v t y ∧ margin r u t x=margin r v t y := by
  induction r generalizing t with
  | zero => exact ⟨eqv t,rfl⟩
  | succ r ih => simp only [TileBoundary.run,margin,(ih t).1,(ih t).2,(ih (t+2^r)).1,(ih (t+2^r)).2,eqv,and_self]

def origin (r N : Nat) (east : Bool) : Int :=
  let q := ((2^r:Nat):Int)*((N:Int)+1)
  if east then q else -q

noncomputable def current (A r N s : Nat) (east : Bool) :=
  let b := origin r N east
  side (genuine A east b) r (sample A east b r) N s

private theorem side_form (A r N s : Nat) (east : Bool) :
    let t:=2^r*s
    current A r N s east =
      w (N+1) s * (TileBoundary.run r (track A (if east then 1 else -1)) t 0 + margin r (track A 0) t 0)
       +w N s*bit (cell (A+t) 0) := by
  let p := 2^r
  let z := (p:Int)*(N:Int)
  let t := p*s
  let b := origin r N east
  let u := grid A east b
  have inner (a : Nat) : u a (z+p-1)=track A (if east then 1 else -1) a 0 := by
    dsimp only [u,grid,track,pos,b,origin,z,p]
    cases east <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> congr 2 <;> ring
  have vertex (a : Nat) : u a (z+p)=bit (cell (A+a) 0) := by
    dsimp only [u,grid,pos,b,origin,z,p]
    cases east <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> congr 2 <;> ring
  have h := (same r u (track A (if east then 1 else -1)) t (z+p-1) 0 inner).1
  have v := (same r u (track A 0) t (z+p) 0 vertex).2
  dsimp only
  change w (N+1) s*((tile (genuine A east b) r (N,s)).2+u t z)+
      w N s*u t ((p:Int)*((N+1:Nat):Int))=_
  rw [actual]
  simp only [summary, show (p:Int)*((N+1:Nat):Int)=z+p by dsimp [z]; ring]
  change w (N+1) s * ((u t z+TileBoundary.run r u t (z+p-1)+margin r u t (z+p))+u t z)+
    w N s*u t (z+p)=_
  rw [h,v,vertex]
  dsimp only [t,p]
  ring_nf
  all_goals simp only [show (2:F)=0 by decide,mul_zero,zero_add]

private theorem center_ticks (r A t : Nat) :
    TileBoundary.run r (track A (-1)) t 0+TileBoundary.run r (track A 1) t 0+
       TileBoundary.run r (bond A) t 0 = bit (cell (A+t) 0)+bit (cell (A+(t+2^r)) 0) := by
  induction r generalizing t with
  | zero =>
    change bit (cell (A+t) (-1)) + bit (cell (A+t) 1) + bit (cell (A+t) 0 && cell (A+t) 1) =
      bit (cell (A+t) 0)+bit (cell (A+(t+1)) 0)
    rw [show A+(t+1)=A+t+1 by omega]
    change _=bit (cell (A+t) 0)+bit (rule _ _ _)
    exact (by decide : ∀ l c r : Bool, bit l+bit r+bit (c && r)=bit c+bit (rule l c r)) _ _ _
  | succ r ih =>
    simp only [TileBoundary.run]
    rw [show 2^(r+1)=2^r+2^r by rw [Nat.pow_succ]; omega]
    have a:=ih t
    have b:=ih (t+2^r)
    rw [Nat.add_assoc t] at b
    linear_combination (norm := (ring_nf; simp only [show (2:F)=0 by decide,mul_zero])) a+b

/-- The mirrored interior interfaces plus the genuine center-bond segment
    leave just two stationary-center observations. -/
theorem center (A r N s : Nat) :
    let p:=2^r
    let t:=p*s
    current A r N s false + current A r N s true + w (N+1) s*TileBoundary.run r (bond A) t 0 =
      w (N+1) s*(bit (cell (A+t) 0) + bit (cell (A+(t+p)) 0)) := by
  dsimp only
  rw [side_form,side_form,←center_ticks]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  ring_nf
  all_goals simp only [show (2:F)=0 by decide,mul_zero,add_zero]

/-- Use the original weights of every fine center bond. The equality thus
    concerns the actual scalar source sum, with no trial mask at the interface. -/
theorem fine_center (A r N s : Nat) :
    let D:=N+1
    let p:=2^r
    let t:=p*s
    current A r N s false + current A r N s true +
      (∑ j ∈ Finset.range p, (state (p*D,t+j)).1*bit (Q (A+(t+j)) 0)) =
      w D s*(bit (cell (A+t) 0) + bit (cell (A+(t+p)) 0)) := by
  dsimp only
  rw [StripClock.sum_center]
  exact center A r N s

/-- The interface is silent under a candidate period once the first sampled
    center tick lies past its transient, even if p has no factor P. -/
noncomputable def measured (A r N s : Nat) : F :=
  current A r N s false+current A r N s true+
    ∑ j ∈ Finset.range (2^r),
      (state (2^r*(N+1),2^r*s+j)).1*bit (Q (A+(2^r*s+j)) 0)

theorem periodic_vertex (A r N s P T : Nat) (late_ : T≤A+2^r*s)
    (per : ∀ t≥T, cell (t+P) 0=cell t 0) :
    measured (A+P) r N s=measured A r N s := by
  unfold measured
  rw [fine_center,fine_center,
    show A+P+2^r*s=(A+2^r*s)+P by omega,
    show A+P+(2^r*s+2^r)=(A+(2^r*s+2^r))+P by omega,per _ late_,per _ (by rw [←Nat.add_assoc]; exact late_.trans (Nat.le_add_right _ _))]

end Rule30Submission.StripVertex
