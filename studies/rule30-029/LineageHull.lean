import Collision

namespace Rule30Submission.LineageHull
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Submission.Collision

def Leftmost (v : Row) (x : Int) : Prop := v x=true ∧ ∀ y<x, v y=false
def Rightmost (v : Row) (x : Int) : Prop := v x=true ∧ ∀ y>x, v y=false

/-- Use the two observed adjacent-black rows, shifting the older row one site. -/
def mark (v : Row) (t : Nat) (x : Int) := bond v t (x-1) || bond v (t+1) x

private theorem left_run (v : Row) (l : Int) (hl : Leftmost v l) (t : Nat) :
    Leftmost (evol v t) (l-t) := by
  induction t with
  | zero => simpa [evol] using hl
  | succ t ih =>
    constructor
    · change rule _ _ _=true
      rw [ih.2 _ (by omega : l-((t+1:Nat):Int)-1<l-(t:Int)),
        ih.2 _ (by omega : l-((t+1:Nat):Int)<l-(t:Int)),
        show l-((t+1:Nat):Int)+1=l-t by omega,ih.1]
      rfl
    · intro y hy
      change rule _ _ _=false
      rw [ih.2 (y-1) (by omega),ih.2 y (by omega),ih.2 (y+1) (by omega)]
      rfl

private theorem right_run (v : Row) (r : Int) (hr : Rightmost v r) (t : Nat) :
    Rightmost (evol v t) (r+t) := by
  induction t with
  | zero => simpa [evol] using hr
  | succ t ih =>
    constructor
    · change rule _ _ _=true
      rw [show r+((t+1:Nat):Int)-1=r+t by omega,ih.1,
        ih.2 _ (by omega : r+(t:Int)<r+((t+1:Nat):Int)),
        ih.2 _ (by omega : r+(t:Int)<r+((t+1:Nat):Int)+1)]
      rfl
    · intro y hy
      change rule _ _ _=false
      rw [ih.2 (y-1) (by omega),ih.2 y (by omega),ih.2 (y+1) (by omega)]
      rfl

/-- At the right edge the two candidate bond bits are complementary. -/
theorem right_choice (v : Row) (t : Nat) (b : Int) (hr : Rightmost (evol v t) b) :
    bond v t (b-1)=evol v t (b-1) ∧ bond v (t+1) b=!(evol v t (b-1)) := by
  constructor
  · rw [bond,sub_add_cancel,hr.1,Bool.and_true]
  · change (rule _ _ _ && rule _ _ _)=_
    rw [show b+1-1=b by omega,hr.1,hr.2 (b+1) (by omega),hr.2 (b+1+1) (by omega)]
    cases evol v t (b-1) <;> rfl

/-- The observed source extrema recover the original hull after subtracting
    the known expansion. This holds for arbitrary nonempty finite seeds. -/
theorem observe (v : Row) (l r : Int) (t : Nat) (hl : Leftmost v l) (hr : Rightmost v r) :
    Leftmost (bond v (t+1)) (l-t-1) ∧ Rightmost (mark v t) (r+t) := by
  have west := left_run v l hl t
  have west' := left_run v l hl (t+1)
  have east := right_run v r hr t
  have east' := right_run v r hr (t+1)
  constructor
  · constructor
    · rw [bond,show l-(t:Int)-1=l-((t+1:Nat):Int) by omega,west'.1,Bool.true_and,
        show l-((t+1:Nat):Int)+1=l-t by omega]
      change rule _ _ _=true
      rw [west.1,west.2 (l-t-1) (by omega)]
      rfl
    · intro y hy
      rw [bond,west'.2 y (by omega),Bool.false_and]
  · constructor
    · obtain ⟨a,b⟩ := right_choice _ _ _ east
      rw [mark,a,b]
      cases evol v t (r+t-1) <;> rfl
    · intro y hy
      rw [mark,bond,bond,sub_add_cancel,east.2 y hy,east'.2 (y+1) (by omega)]
      simp

private theorem unique_left {v : Row} {a b : Int} (h : Leftmost v a) (g : Leftmost v b) : a=b := by
  by_contra ne
  rcases (by omega : a<b ∨ b<a) with k|k
  · exact Bool.noConfusion (h.1.symm.trans (g.2 a k))
  · exact Bool.noConfusion (g.1.symm.trans (h.2 b k))

private theorem unique_right {v : Row} {a b : Int} (h : Rightmost v a) (g : Rightmost v b) : a=b := by
  by_contra ne
  rcases (by omega : a<b ∨ b<a) with k|k
  · exact Bool.noConfusion (g.1.symm.trans (h.2 b k))
  · exact Bool.noConfusion (h.1.symm.trans (g.2 a k))

theorem recover (v : Row) (t : Nat) (L R : Int) (bounded : ∃ l r,Leftmost v l ∧ Rightmost v r) :
    (Leftmost (bond v (t+1)) L ∧ Rightmost (mark v t) R) ↔
      Leftmost v (L+t+1) ∧ Rightmost v (R-t) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨l,r,hl,hr⟩ := bounded
    obtain ⟨c,d⟩ := observe _ _ _ t hl hr
    have eqL := unique_left a c
    have eqR := unique_right b d
    simpa only [show L+(t:Int)+1=l by omega,show R-(t:Int)=r by omega] using And.intro hl hr
  · rintro ⟨hl,hr⟩
    simpa only [show L+(t:Int)+1-t-1=L by omega,sub_add_cancel] using observe _ _ _ t hl hr

/-- Two exact spatial extrema characterize a translated singleton ancestor at a known age. -/
theorem singleton_iff (v : Row) (t : Nat) (p : Int) (bounded : ∃ l r,Leftmost v l ∧ Rightmost v r) :
    (Leftmost (bond v (t+1)) (p-t-1) ∧ Rightmost (mark v t) (p+t)) ↔ v=one p := by
  rw [recover _ _ _ _ bounded,show p-(t:Int)-1+t+1=p by omega,add_sub_cancel_right]
  constructor
  · rintro ⟨hl,hr⟩
    funext y
    by_cases here : y=p
    · simpa [one,here] using hl.1
    · rw [one,decide_eq_false here]
      rcases (by omega : y<p ∨ p<y) with k|k
      · exact hl.2 y k
      · exact hr.2 y k
  · rintro rfl
    constructor <;> constructor
    · simp [one]
    · intro y hy; simp [one,show y≠p by omega]
    · simp [one]
    · intro y hy; simp [one,show y≠p by omega]

end Rule30Submission.LineageHull
