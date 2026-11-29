import AncestralRays

namespace Rule30Submission.FiniteReservoir
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals Rule30RightPeriods
open Rule30Submission SourceMemory AncestralComb AncestralRays

/-- In the frame travelling with the right edge, exactly one discrepancy
    persists and one further bit switches with time parity. -/
theorem two_cells (t : Nat) (x : Int) :
    delta 1 t x=(decide (x=(t:Int)+1) || (decide (x=(t:Int)) && (t%2==1))) := by
  by_cases early : x<t
  · simp [delta,film,early,show x≠(t:Int)+1 by omega,show x≠(t:Int) by omega]
  by_cases edge : x=t
  · subst x
    have b : cell t (t:Int)=true:=R_zero t
    by_cases o : t%2=1 <;>
      simp [delta,film,evenSite,b,o,show (t:Int)%2=0 ↔ ¬t%2=1 by omega]
  · have w:=cell_eq_false_of_gt t x (by omega)
    simp [delta,film,w,edge,early,show ¬x<(t:Int)+1 by omega]

/-- Exactly one actual adjacent-black product differs on each absolute row. -/
theorem one_bond (t : Nat) (x : Int) :
    xor (Q t x) (film 1 t x && film 1 t (x+1)) =
      decide (x=(if t%2=0 then (t:Int) else (t:Int)-1)) := by
  rw [AncestralRays.source 1 (by decide),rays]
  norm_num only [Nat.cast_one,add_sub_cancel_right]
  by_cases h : t%2=0
  · simp only [h,show ((0:Nat)==1)=false by decide,Bool.and_false,Bool.false_xor]
    by_cases e : x=(t:Int)
    · subst x; simp [evenSite]; omega
    · simp [e]
  · simp only [show t%2=1 by omega,beq_self_eq_true,Bool.and_true]
    by_cases e : x=(t:Int)
    · subst x
      simp [evenSite,show (t:Int)%2≠0 by omega]
    · simp [e]

/-- The maximal interval carrying the fixed spatial checkerboard around the
    interface has two or four cells. The two exterior neighbors disagree,
    while every cell between the displayed endpoints agrees. -/
theorem checker_interval (t : Nat) :
    let left : Int := (t:Int)-1
    let right : Int := if t%2=0 then t else (t:Int)+2
    film 1 t (left-1)≠evenSite (left-1) ∧
    (∀ x, left≤x → x≤right → film 1 t x=evenSite x) ∧
    film 1 t (right+1)≠evenSite (right+1) := by
  have d₁:=R_one_eq t
  have d₂:=(R_two_eq_one t).trans d₁
  change cell t ((t:Int)-1)=(t%2==1) at d₁
  change cell t ((t:Int)-2)=(t%2==1) at d₂
  by_cases h : t%2=0
  · simp only [ite_eq_left h]
    have odd_ : t%2≠1 := by omega
    constructor
    · simp [film,show (t:Int)-1-1=(t:Int)-2 by omega,show (t:Int)-2<t by omega,d₂,odd_,
        evenSite,show ((t:Int)-2)%2=0 by omega]
    constructor
    · intro x l r
      rcases (show x=(t:Int)-1 ∨ x=(t:Int) by omega) with e|e <;> subst x
      · simp [film,show (t:Int)-1<t by omega,d₁,odd_,evenSite,show ((t:Int)-1)%2≠0 by omega]
      · simp [film]
    · simp [film,evenSite,show ((t:Int)+1)%2≠0 by omega]
  · simp only [ite_eq_right h]
    have odd_ : t%2=1 := by omega
    constructor
    · simp [film,show (t:Int)-1-1=(t:Int)-2 by omega,show (t:Int)-2<t by omega,d₂,odd_,
        evenSite]; omega
    constructor
    · intro x l r
      rcases (show x=(t:Int)-1 ∨ x=t ∨ x=(t:Int)+1 ∨ x=(t:Int)+2 by omega) with e|e|e|e <;> subst x
      · simp [film,show (t:Int)-1<t by omega,d₁,odd_,evenSite,show ((t:Int)-1)%2=0 by omega]
      · simp [film]
      · simp [film,evenSite,show ((t:Int)+1)%2=0 by omega]
      · simp [film,evenSite,show ¬(t:Int)+2<t by omega,show ¬(t:Int)+2<t+1 by omega,
          show (t:Int)+2≠t+1 by omega]; omega
    · simp [film,evenSite,show ¬(t:Int)+2+1<t by omega,show ¬(t:Int)+2+1<t+1 by omega,
        show (t:Int)+2+1≠t+1 by omega,show ((t:Int)+2+1)%2=0 by omega]

/-- At each sufficiently deep ray and for any prescribed period P, both
    actual backgrounds share explicit white-to-black violations arbitrarily
    late. Hence no one temporal period supports an arbitrarily deep reservoir
    moving with the two-site discrepancy. -/
theorem no_reservoir (P j n : Nat) (pos : 0<P) (deep : 2*P≤j+1) :
    let t:=(j+1)/2-P+n*2^j
    cell t ((t:Int)-j)=false ∧ film 1 t ((t:Int)-j)=false ∧
    cell (t+P) ((t+P:Nat)-j)=true ∧ film 1 (t+P) ((t+P:Nat)-j)=true := by
  have jp : 1≤j := by omega
  have clk : Per j (2^j):=R_periodic j
  have white:=R_lt (j:=j) (t:=(j+1)/2-P) (by omega)
  have black:=R_half jp
  have a:=clk.mul n ((j+1)/2-P)
  have b:=clk.mul n ((j+1)/2)
  rw [white] at a; rw [black] at b
  let t:=(j+1)/2-P+n*2^j
  have eqn : t+P=(j+1)/2+n*2^j := by dsimp [t]; omega
  change R j t=false ∧ film 1 t ((t:Int)-j)=false ∧
    R j (t+P)=true ∧ film 1 (t+P) ((t+P:Nat)-j)=true
  have lit : R j (t+P)=true := eqn ▸ b
  change cell t ((t:Int)-j)=false at a
  change cell (t+P) ((t+P:Nat)-j)=true at lit
  exact ⟨a,by simp [film,show (t:Int)-j<t by omega,a],lit,
    by rw [film,ite_eq_left (show ((t+P:Nat):Int)-j<(t+P:Nat) by omega)]; exact lit⟩

/-- Every spatially periodic eastern half-line of the width-one control begins
    strictly beyond its last black cell. Its entire periodic tail is white. -/
theorem right_tail (t P : Nat) (a : Int) (pos : 0<P) :
    (∀ x ≥ a, film 1 t (x+P)=film 1 t x) ↔ (t:Int)+1<a := by
  have cap : film 1 t ((t:Int)+1)=true := by simp [film]
  have vacuum (x : Int) (east : (t:Int)+1<x) : film 1 t x=false := by
    simp [film,show ¬x<t by omega,show ¬x<t+1 by omega,show x≠t+1 by omega]
  constructor
  · intro per
    by_contra! inside
    have h:=per ((t:Int)+1) inside
    rw [cap,vacuum _ (by omega)] at h
    contradiction
  · intro east x hx
    rw [vacuum _ (by omega),vacuum _ (by omega)]

end Rule30Submission.FiniteReservoir
