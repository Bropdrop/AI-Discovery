import R031

namespace Rule30Submission.ReturnAncestry
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.Collision

/-- If a marked discrepancy has a clear eastern interval of length 2h,
its fastest rightward signal changes the discrepancy at the midpoint in h ticks. -/
theorem next_defect (u v : Row) (x : Int) (h : Nat) (pos : 0<h)
    (marked : u x≠v x)
    (returns : xor (evol u h (x+h)) (evol v h (x+h))=xor (u (x+h)) (v (x+h))) :
    ∃ d : Nat, 0<d ∧ d≤2*h ∧ u (x+d)≠v (x+d) := by
  by_contra! clear
  have same (z : Int) (a : x<z) (b : z≤x+2*h) : u z=v z := by
    simpa only [show x+((z-x).toNat : Int)=z by omega] using
      clear (z-x).toNat (by omega) (by omega)
  have tip := CounterLift.tip_flip u v h (x+h)
    (fun z a b=>same z (by omega) (by omega))
    (by simpa only [show x+(h:Int)-h=x by omega] using marked)
  have quiet := same (x+h) (by omega) (by omega)
  exact tip ((by decide : ∀ a b c d : Bool, xor a b=xor c d → c=d → a=b) _ _ _ _ returns quiet)

/-- A synchronous return need only preserve the XOR of the two words.
It then forces one further spatial discrepancy per 2h sites east of any marked one. -/
theorem count (u v : Row) (x : Int) (h L n : Nat) (pos : 0<h)
    (marked : u x≠v x) (room : 2*h*n≤L)
    (returns : ∀ i : Nat, i≤L →
      xor (evol u h (x+i)) (evol v h (x+i))=xor (u (x+i)) (v (x+i))) :
    n+1 ≤ ((Finset.range (L+1)).filter fun i : Nat=>u (x+i)≠v (x+i)).card := by
  classical
  have chain (m : Nat) (cap : 2*h*m≤L) :
      ∃ S : Finset Nat, S.card=m+1 ∧ ∃ last : Nat, last∈S ∧ last≤2*h*m ∧
        ∀ i∈S, i≤last ∧ u (x+i)≠v (x+i) := by
    induction m with
    | zero => exact ⟨{0},by simp,0,by simp,by simp,by simpa using marked⟩
    | succ m ih =>
      rw [Nat.mul_succ] at cap
      obtain ⟨S,card,last,mem,size,all⟩ := ih (by omega)
      have again := returns (last+h) (by omega)
      have add (d : Nat) : x+((last+d:Nat):Int)=x+last+d := by omega
      rw [add h] at again
      obtain ⟨d,good,small,next⟩ := next_defect u v (x+last) h pos (all last mem).2 again
      let z := last+d
      have bigger : last<z := by dsimp [z]; omega
      have fresh : z∉S := fun hi => (Nat.not_le_of_lt bigger) (all z hi).1
      refine ⟨insert z S,by simp [fresh,card],z,Finset.mem_insert_self ..,?_,?_⟩
      · rw [Nat.mul_succ]; dsimp [z]; omega
      · intro i inside
        rcases Finset.mem_insert.mp inside with rfl|old
        · exact ⟨le_rfl,by simpa only [z,add d] using next⟩
        · exact ⟨by have := (all i old).1; omega,(all i old).2⟩
  obtain ⟨S,card,last,mem,size,all⟩ := chain n room
  rw [←card]
  apply Finset.card_le_card
  intro i hi
  have ⟨bound,on⟩:=all i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),on⟩

private theorem restart (t h : Nat) (x : Int) : evol (cell t) h x=cell (t+h) x := by
  have same : evol seed t = cell t := funext (evol_seed t)
  rw [←same,←CounterLift.shift,evol_seed]

/-- Four rows of the actual singleton. The two age gaps down the spacetime
rectangle equal h. Unordered agreement of the two pairs of bits suffices. -/
theorem singleton (a b h L n : Nat) (x : Int) (pos : 0<h)
    (marked : cell a x≠cell b x) (room : 2*h*n≤L)
    (returns : ∀ i : Nat, i≤L →
      xor (cell (a+h) (x+i)) (cell (b+h) (x+i))=xor (cell a (x+i)) (cell b (x+i))) :
    n+1 ≤ ((Finset.range (L+1)).filter fun i : Nat=>cell a (x+i)≠cell b (x+i)).card :=
  count _ _ x h L n pos marked room (by simpa only [restart] using returns)


/-- In a genuine row an occupied site with 2h white sites to one side sends
an unambiguous black signal h sites into that side in h ticks. -/
theorem white_collars (u : Row) (x : Int) (h : Nat) (active : u x=true) :
    ((∀ z, x-2*h≤z → z<x → u z=false) → evol u h (x-h)=true) ∧
    ((∀ z, x<z → z≤x+2*h → u z=false) → evol u h (x+h)=true) := by
  constructor
  · intro clear
    rw [CounterLift.light u (one x) h (x-h) (by
      intro z lo hi
      by_cases eq : z=x
      · subst z; simp [one,active]
      · simp only [one,decide_eq_false eq]; exact clear z (by omega) (by omega)),
      translate,show x-(h:Int)-x= - (h:Int) by omega]
    exact cell_left_edge h
  · intro clear
    rw [CounterLift.light u (one x) h (x+h) (by
      intro z lo hi
      by_cases eq : z=x
      · subst z; simp [one,active]
      · simp only [one,decide_eq_false eq]; exact clear z (by omega) (by omega)),
      translate,show x+(h:Int)-x= (h:Int) by omega]
    simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero h

/-- At each of the two outer sites of the latest actual row in a spacetime
rectangle, just that row contributes. A returned centered radius must omit both. -/
theorem last_edges (a b h : Nat) (ab : a<b) (hp : 0<h) (x : Int)
    (edge : x= -((b+h:Nat):Int) ∨ x=((b+h:Nat):Int)) :
    xor (cell (a+h) x) (cell (b+h) x) ≠ xor (cell a x) (cell b x) := by
  rcases edge with rfl|rfl
  · rw [cell_left_edge,cell_eq_false_of_lt (a+h) _ (by omega),
        cell_eq_false_of_lt a _ (by omega),cell_eq_false_of_lt b _ (by omega)]
    decide
  · have tip : cell (b+h) ((b+h:Nat):Int)=true := by
      simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero (b+h)
    rw [tip,Rule30Diagonals.cell_eq_false_of_gt (a+h) _ (by omega),
        Rule30Diagonals.cell_eq_false_of_gt a _ (by omega),
        Rule30Diagonals.cell_eq_false_of_gt b _ (by omega)]
    decide

end Rule30Submission.ReturnAncestry
