import R028

namespace Rule30Submission.Latency
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals Rule30RightPeriods
open Rule30Submission.Collision Rule30Submission.CounterLift

/-- Append isolated black cells at the even offsets 2,4,...,2m. -/
def extend (u : Row) (R : Int) (m : Nat) : Row := fun x =>
  if x≤R then u x else decide (x≤R+2*m ∧ (x-R)%2=0)

private theorem bit_case (p : Prop) [Decidable p] :
    decide p=(if p then true else false) := by by_cases h:p <;> simp [h]

private theorem agree_one (u : Row) (R : Int) (m : Nat) (off : ∀ x>R, u x=false)
    (x : Int) (h : x≤R) : evol (extend u R m) 1 x=evol u 1 x := by
  apply light
  intro z l r
  by_cases hz : z≤R
  · simp [extend,hz]
  · have : z=R+1 := by omega
    subst z
    simp (disch := omega) [extend,off]

private theorem ext_at (u : Row) (R : Int) (m : Nat) (edge : u R=true)
    (x : Int) (h : R≤x) :
    extend u R m x=decide (x≤R+2*m ∧ (x-R)%2=0) := by
  by_cases e : x=R
  · subst x; simp (disch := omega) [extend,edge]
  · simp [extend,show ¬x≤R by omega]

private theorem last_one (u : Row) (R : Int) (off : ∀ x>R, u x=false) (edge : u R=true)
    (x : Int) (right : R<x) : evol u 1 x=decide (x=R+1) := by
  by_cases h : x=R+1
  · subst x; simp (disch := omega) [evol,rule,off,edge]
  · simp (disch := omega) [evol,rule,off,h]

private theorem tail_one (u : Row) (R : Int) (m : Nat) (edge : u R=true)
    (x : Int) (right : R<x) :
    evol (extend u R m) 1 x=decide ((x≤R+2*m ∧ (x-R)%2=0) ∨ x=R+2*m+1) := by
  change rule (extend u R m (x-1)) (extend u R m x) (extend u R m (x+1))=_
  rw [ext_at _ _ _ edge _ (by omega),ext_at _ _ _ edge _ (by omega),
      ext_at _ _ _ edge _ (by omega)]
  simp only [rule,bit_case]
  split_ifs <;> first | rfl | exfalso; omega

/-- The first two emissions differ at exactly one site of the second row,
    arbitrarily far from the original eastern edge. The next emission flips at that edge. -/
theorem isolated_difference (u : Row) (R : Int) (m : Nat) (hm : 0<m)
    (off : ∀ x>R, u x=false) (pair : u (R-1)=true ∧ u R=true) :
    (∀ x, bond (extend u R m) 0 x=bond u 0 x) ∧
    (∀ x, bond (extend u R m) 1 x=xor (bond u 1 x) (decide (x=R+2*m))) ∧
    bond (extend u R m) 2 R= !(bond u 2 R) := by
  obtain ⟨neighbor,edge⟩ := pair
  have middle : evol u 1 R=false := by simp [evol,rule,neighbor,edge]
  have left (x : Int) (hx : x≤R) := agree_one u R m off x hx
  have far (x : Int) (hx : R<x) := last_one u R off edge x hx
  have top (x : Int) (hx : R<x) := tail_one u R m edge x hx
  refine ⟨?_,?_,?_⟩
  · intro x
    change (extend u R m x && extend u R m (x+1))=(u x && u (x+1))
    by_cases west : x<R
    · simp only [extend,ite_eq_left (by omega : x≤R),ite_eq_left (by omega : x+1≤R)]
    · rw [ext_at _ _ _ edge x (by omega),ext_at _ _ _ edge (x+1) (by omega)]
      rw [off (x+1) (by omega),Bool.and_false]
      simp only [bit_case]
      split_ifs <;> first | rfl | exfalso; omega
  · intro x
    unfold bond
    by_cases west : x<R
    · simp (disch := omega) [left,show x≠R+2*m by omega]
    · by_cases seam : x=R
      · subst x; simp (disch := omega) [left,middle]; omega
      · rw [top x (by omega),top (x+1) (by omega),far x (by omega),far (x+1) (by omega)]
        simp only [bit_case]
        split_ifs <;> first | rfl | exfalso; omega
  · change (rule (evol (extend u R m) 1 (R-1)) (evol (extend u R m) 1 R)
      (evol (extend u R m) 1 (R+1)) &&
      rule (evol (extend u R m) 1 (R+1-1)) (evol (extend u R m) 1 (R+1))
      (evol (extend u R m) 1 (R+1+1)))=_
    unfold bond
    change _= !(rule (evol u 1 (R-1)) (evol u 1 R) (evol u 1 (R+1)) &&
      rule (evol u 1 (R+1-1)) (evol u 1 (R+1)) (evol u 1 (R+1+1)))
    rw [show R+1-1=R by omega]
    simp only [left (R-1) (by omega),left R (by omega),middle,
      far (R+1) (by omega),far (R+1+1) (by omega),top (R+1) (by omega),
      top (R+1+1) (by omega),rule,bit_case]
    split_ifs <;> simp <;> omega

/-- Every odd-aged genuine singleton restart admits a finite alternative with
    identical entire first source row and identical second row throughout any
    prescribed radius, while the subsequent bond at the original edge is flipped. -/
theorem singleton_latency (A radius : Nat) (odd : A%2=1) :
    ∃ v : Row, Bounded v ∧
      (∀ x, bond v 0 x=bond (cell A) 0 x) ∧
      (∀ x : Int, x≤(A:Int)+radius → bond v 1 x=bond (cell A) 1 x) ∧
      bond v 2 A= !(bond (cell A) 2 A) := by
  let m:=radius+1
  have off (x : Int) (hx : (A:Int)<x) := cell_eq_false_of_gt A x hx
  have edge : cell A (A:Int)=true := R_zero A
  have near : cell A ((A:Int)-1)=true := by
    have h:=R_one_eq A
    change cell A ((A:Int)-1)=(A%2==1) at h
    simpa [odd] using h
  obtain ⟨first,second,third⟩ := isolated_difference (cell A) A m
    (by dsimp [m]; omega) off ⟨near,edge⟩
  refine ⟨extend (cell A) A m,⟨A+2*m,?_⟩,first,?_,third⟩
  · intro x h
    rcases h with h|h
    · rw [extend,ite_eq_left (by omega),cell_eq_false_of_lt _ _ (by omega)]
    · rw [extend,ite_eq_right (by omega),decide_eq_false (by omega)]
  · intro x hx
    rw [second]
    rw [decide_eq_false (by dsimp [m]; omega),Bool.xor_false]

/-- Within any bounded observation window the alternative can also be produced by
    a finite time-zero ancestor and compared at the very same odd age. -/
theorem same_age (A radius : Nat) (odd : A%2=1) :
    ∃ z : Row, Bounded z ∧
      (∀ n≤1, ∀ x : Int, (A:Int)-radius≤x → x≤(A:Int)+radius →
        bond z (A+n) x=Rule30Submission.SourceMemory.Q (A+n) x) ∧
      bond z (A+2) A= !(Rule30Submission.SourceMemory.Q (A+2) A) := by
  obtain ⟨v,_,first,second,third⟩ := singleton_latency A radius odd
  obtain ⟨z,bounded,patch⟩ := CounterLift.patch v A (A+radius+3)
  have actual (n : Nat) (x : Int) :
      bond (cell A) n x=Rule30Submission.SourceMemory.Q (A+n) x := by
    have base : evol seed A=cell A := funext (evol_seed A)
    unfold bond Rule30Submission.SourceMemory.Q
    rw [←base,←CounterLift.shift,←CounterLift.shift,evol_seed,evol_seed]
  have copied (n : Nat) (hn : n≤2) (x : Int) (l : (A:Int)-radius≤x)
      (h : x≤(A:Int)+radius) : bond z (A+n) x=bond v n x := by
    unfold bond
    rw [CounterLift.shift,CounterLift.shift]
    rw [light (evol z A) v n x (fun y low high => patch y (by omega) (by omega)),
      light (evol z A) v n (x+1) (fun y low high => patch y (by omega) (by omega))]
  refine ⟨z,bounded,?_,?_⟩
  · intro n hn x l h
    rw [copied n (by omega) x l h,←actual]
    rcases (by omega : n=0 ∨ n=1) with hn|hn
    · subst n; exact first x
    · subst n; exact second x h
  · rw [copied 2 (by omega) A (by omega) (by omega),third,actual]

end Rule30Submission.Latency
