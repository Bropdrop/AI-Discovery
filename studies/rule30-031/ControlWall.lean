import R030
import Ruliology.CellularAutomata.Rule30Ether
import Ruliology.CellularAutomata.Rule30FiniteConfigs

namespace Rule30Submission.ControlWall
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Ether Rule30StripCertificates
open Rule30Submission.Collision Rule30Submission.CounterLift

-- The official alternating wall's phase-one boundary word and 13-cell wall.
private def word := [true,false,true,false]
private def bricks := [false,true,true,false,false,false,true,true,false,true,false,false,false]
private def east := drv (wordAt word) (config 3 1 6 bricks)
private def west (t : Nat) (x : Int) := ether ((x+3)%7).toNat (t+1)
private def film (t : Nat) (x : Int) := if x<0 then west t x else east t x.toNat

/-- The phase-one alternating ether-wall configuration from RULE30-003. -/
def wall : Row := film 0

def difference (u : Row) (P t : Nat) (x : Int) := xor (bond u (t+P) x) (bond u t x)

private theorem east_at (t : Nat) (x : Int) (hx : 0≤x) : film t x=east t x.toNat :=
  ite_eq_right (by omega)

private theorem west_at (t : Nat) (x : Int) (hx : x≤1) : film t x=west t x := by
  by_cases neg : x<0
  · exact ite_eq_left neg
  rcases (by omega : x=0 ∨ x=1) with e|e <;> subst x
  · rw [east_at t 0 (by decide)]
    exact (drv_col0 ..).trans (aligned_spec (w:=word) (j0:=3) (s:=1) (by decide) t).symm
  · have row:=config_pure_ether word 3 1 6 1 (by decide) (by decide) (by decide)
        bricks (by decide) (by decide) t
    simp only [rowOf,etherRow,seg,List.cons.injEq,and_true] at row
    rw [east_at t 1 (by decide)]
    change drv _ _ t 1=ether 4 (t+1)
    exact row.trans (ether_congr rfl (by omega))

private theorem history (t : Nat) (x : Int) : evol wall t x=film t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [evol,ih]
    by_cases side : x≤0
    · rw [west_at _ _ (by omega),west_at _ _ (by omega),west_at _ _ (by omega),west_at _ _ (by omega)]
      unfold west
      rw [ether_rule ((x+3)%7).toNat (t+1)]
      have l : ether (((x-1+3)%7).toNat) (t+1) = ether (((x+3)%7).toNat+6) (t+1) :=
        ether_congr (by omega) rfl
      have r : ether (((x+1+3)%7).toNat) (t+1) = ether (((x+3)%7).toNat+1) (t+1) :=
        ether_congr (by omega) rfl
      rw [l,r]
    · rw [east_at _ _ (by omega),east_at _ _ (by omega),east_at _ _ (by omega),east_at _ _ (by omega)]
      let j:=(x-1).toNat
      rw [show x.toNat=j+1 by dsimp [j]; omega,show (x+1).toNat=j+2 by dsimp [j]; omega]
      rfl

theorem right_bound (t : Nat) (x : Int) (far : 19+t<x) : evol wall t x=false := by
  induction t generalizing x with
  | zero =>
    change film 0 x=false
    rw [east_at _ _ (by omega),east,drv_init _ _ _ (by omega),config_finite _ _ _ _ _ (by omega)]
  | succ t ih =>
    simp only [evol,ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    rfl

private theorem left (t : Nat) (x : Int) (hx : x≤0) :
    evol wall t x=ether (3+6*(-x).toNat) (t+1) := by
  rw [history,west_at _ _ (by omega),west]
  exact ether_congr (by omega) rfl

private theorem sample (t n j a : Nat) (phase : t%4=a%4) :
    evol wall t (-7*(n:Int)-j)=ether (3+6*j) (a+1) := by
  have e:=left t (-7*(n:Int)-j) (by omega)
  refine e.trans (ether_congr ?_ (by omega))
  rw [show (-(-7*(n:Int)-j)).toNat=7*n+j by omega]
  omega

/-- At all observers x = -7n on the same right-finite orbit and all lags
    2 modulo 4, the nonconstant center agrees at every tick. The discrepancies
    of the two specified adjacent bonds alternate in opposite phases. -/
theorem phases (n m t : Nat) :
    let z: Int := -7*n
    let P:=4*m+2
    evol wall t z=decide (t%2=0) ∧ evol wall (t+P) z=evol wall t z ∧
      difference wall P t (z-3)=decide (t%2=1) ∧
      difference wall P t (z-2)=decide (t%2=0) := by
  let z: Int := -7*n
  let P:=4*m+2
  have now (j : Nat) : evol wall t (z-j)=ether (3+6*j) (t%4+1) :=
    sample t n j (t%4) (by omega)
  have later (j : Nat) : evol wall (t+P) (z-j)=ether (3+6*j) (t%4+2+1) :=
    sample _ n j (t%4+2) (by dsimp [P]; omega)
  change evol wall t z=_ ∧ evol wall (t+P) z=evol wall t z ∧
    difference wall P t (z-3)=_ ∧ difference wall P t (z-2)=_
  have n0:=now 0
  have l0:=later 0
  simp only [Nat.cast_zero,sub_zero] at n0 l0
  have n1:=now 1
  have n2:=now 2
  have n3:=now 3
  have l1:=later 1
  have l2:=later 2
  have l3:=later 3
  simp only [Nat.cast_ofNat,Nat.cast_one] at n1 n2 n3 l1 l2 l3
  simp only [difference,bond,n0,l0,show z-3+1=z-2 by omega,
    show z-2+1=z-1 by omega,n3,n2,n1,l3,l2,l1]
  rw [show t%2=(t%4)%2 by omega]
  generalize ht:t%4=a
  have h : a<4 := by omega
  interval_cases a <;> decide

/-- Agreement of the two bonds can never occur simultaneously, even though
    the observer and infinitely many translates remain silent on the same lag. -/
theorem joint (n m t : Nat) :
    let z: Int := -7*n
    let P:=4*m+2
    evol wall (t+P) z=evol wall t z ∧
      xor (difference wall P t (z-3)) (difference wall P t (z-2))=true := by
  dsimp only
  obtain ⟨_,silent,left,right⟩:=phases n m t
  refine ⟨silent,?_⟩
  rw [left,right]
  rcases (by omega : t%2=0 ∨ t%2=1) with a|a <;> simp [a]

/-- For the staggered two-bond observation, the very same discrepancies
    instead coincide at every tick. Each fires on every odd tick, and the
    staggered XOR genuinely agrees across the lag at every observer. -/
theorem staggered (n m t : Nat) :
    let z : Int := -7*n
    let P:=4*m+2
    let sig (s : Nat):=xor (bond wall s (z-3)) (bond wall (s+1) (z-2))
    difference wall P t (z-3)=decide (t%2=1) ∧
      difference wall P (t+1) (z-2)=decide (t%2=1) ∧ sig (t+P)=sig t := by
  dsimp only
  have old:=(phases n m t).2.2.1
  have future:=(phases n m (t+1)).2.2.2
  simp only [show ((t+1)%2=0) ↔ t%2=1 by omega] at future
  refine ⟨old,future,?_⟩
  rw [show t+(4*m+2)+1=t+1+(4*m+2) by omega]
  exact (by decide : ∀ a b c d : Bool,xor a b=xor c d → xor a c=xor b d)
    _ _ _ _ (old.trans future.symm)

/-- The two permanent observers alone exclude any nonempty initial row with
    a leftmost black cell, with no hypothesized condition on its right half. -/
theorem no_leftmost_copy (v : Row) (lo : Int) (on : v lo=true)
    (off : ∀ x<lo,v x=false) (a b : Int) (distinct : a≠b) :
    ¬∃T P : Nat, 0<P ∧ ∀ t≥T,
      evol v (t+P) a=evol v t a ∧ evol v (t+P) b=evol v t b := by
  rintro ⟨T,P,pos,quiet⟩
  exact Rule30FiniteConfigs.jen on off a b distinct
    ⟨⟨T,P,pos,fun t h=>(quiet t h).1⟩,⟨T,P,pos,fun t h=>(quiet t h).2⟩⟩

end Rule30Submission.ControlWall
