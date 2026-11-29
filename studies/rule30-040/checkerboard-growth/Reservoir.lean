import Growth

namespace Rule30Submission.FiniteGrowth

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth

/-- Words are ordered from east to west, starting at the right edge. -/
def Fits (f : Row) : List Bool → Int → Prop
  | [], _ => True
  | b::bs, z => f z=b ∧ Fits f bs (z-1)

private theorem fit_append (f : Row) (u v : List Bool) (z : Int) :
    Fits f (u++v) z ↔ Fits f u z ∧ Fits f v (z-(u.length : Int)) := by
  induction u generalizing z with
  | nil => simp [Fits]
  | cons b bs ih =>
    change (f z=b ∧ Fits f (bs++v) (z-1)) ↔ (f z=b ∧ Fits f bs (z-1)) ∧ _
    rw [ih, show z-1-(bs.length : Int) = z-((b::bs).length : Int) by simp; omega]
    exact and_assoc.symm

/-- Invert one time step in coordinates measured from the advancing right edge. -/
def inverse (a b : Bool) : List Bool → List Bool
  | [] => []
  | y::ys =>
    let x := xor y (b || a)
    x :: inverse b x ys

private theorem inverse_length (a b : Bool) (w : List Bool) : (inverse a b w).length=w.length := by
  induction w generalizing a b with
  | nil => rfl
  | cons y ys ih => simp [inverse, ih]

private theorem inverse_correct (f : Row) (w : List Bool) (z : Int) (a b : Bool)
    (east2 : f (z+2)=a) (east1 : f (z+1)=b) (old : Fits f (inverse a b w) z) :
    Fits (next f) w (z+1) := by
  induction w generalizing z a b with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := old
    constructor
    · unfold next
      rw [show z+1-1=z by omega, show z+1+1=z+2 by omega, head, east1, east2]
      cases y <;> cases a <;> cases b <;> rfl
    · have result := ih (z-1) b (xor y (b || a))
        (by rw [show z-1+2=z+1 by omega]; exact east1)
        (by rw [show z-1+1=z by omega]; exact head) tail
      rwa [show z-1+1=z+1-1 by omega] at result

private theorem split_inverse (a b : Bool) (u v : List Bool) :
    ∃ c d : Bool, inverse a b (u++v) = inverse a b u ++ inverse c d v := by
  induction u generalizing a b with
  | nil => exact ⟨a,b,rfl⟩
  | cons y ys ih =>
    obtain ⟨c,d,h⟩ := ih b (xor y (b || a))
    exact ⟨c,d,congrArg (List.cons (xor y (b || a))) h⟩

def marker := [true,false,false,false,true]
private def pad := [false,false,true]
private def suffixA := [false,false,true,true,true,true,false,false,false,true]
private def suffixB := [false,true,false,true,true,true,false,false,false,true]
private def Safe (w : List Bool) :=
  (∃ p, w=p++suffixA) ∨ (∃ p, w=p++suffixB)

/-- The only finite table needed in the arbitrary-length construction. -/
private theorem local_table (a b : Bool) :
    ((inverse a b suffixA ++ pad).drop 3 = suffixA ∨
     (inverse a b suffixA ++ pad).drop 3 = suffixB) ∧
    ((inverse a b suffixB ++ pad).drop 3 = suffixA ∨
     (inverse a b suffixB ++ pad).drop 3 = suffixB) := by
  cases a <;> cases b <;> decide

private theorem preserve_suffix {w s : List Bool} (p : List Bool) (eqn : w=p++s)
    (table : ∀ a b, (inverse a b s ++ pad).drop 3=suffixA ∨
                    (inverse a b s ++ pad).drop 3=suffixB) : Safe (inverse false false w ++ pad) := by
  obtain ⟨c,d,cut⟩ := split_inverse false false p s
  let part := inverse c d s ++ pad
  have join : inverse false false w ++ pad = (inverse false false p ++ part.take 3) ++ part.drop 3 := by
    rw [eqn, cut]
    simp only [List.append_assoc, List.take_append_drop, part]
  rcases table c d with h | h
  · exact Or.inl ⟨_, join.trans (congrArg (List.append _) h)⟩
  · exact Or.inr ⟨_, join.trans (congrArg (List.append _) h)⟩

/-- Predecessor prefixes for successive four-site gains. -/
def sourceWord : Nat → List Bool
  | 0 => marker
  | n+1 => inverse false false (sourceWord n) ++ pad

theorem prefix_length (n : Nat) : (sourceWord n).length=3*n+5 := by
  induction n with
  | zero => decide
  | succ n ih => rw [sourceWord, List.length_append, inverse_length, ih]; change _ + 3 = _; omega

private theorem first_black (n : Nat) : ∃ v, sourceWord n=true::v := by
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨v,h⟩ := ih
    rw [sourceWord, h]
    exact ⟨_,rfl⟩

private theorem safe_from_two (n : Nat) : Safe (sourceWord (n+2)) := by
  induction n with
  | zero => exact Or.inl ⟨[true], rfl⟩
  | succ n ih =>
    rcases ih with ⟨p,h⟩ | ⟨p,h⟩
    · exact preserve_suffix p h (fun a b => (local_table a b).1)
    · exact preserve_suffix p h (fun a b => (local_table a b).2)

theorem prefix_marker (n : Nat) : ∃ p, sourceWord n = p ++ marker := by
  cases n with
  | zero => exact ⟨[],rfl⟩
  | succ n =>
    cases n with
    | zero => exact ⟨[true,true,true],rfl⟩
    | succ n =>
      rcases safe_from_two n with ⟨p,h⟩ | ⟨p,h⟩
      · exact ⟨p++[false,false,true,true,true], by rw [h, List.append_assoc]; rfl⟩
      · exact ⟨p++[false,true,false,true,true], by rw [h, List.append_assoc]; rfl⟩

private theorem marker_at (f : Row) (n : Nat) (r : Int)
    (fit : Fits f (sourceWord n) (r+(sourceWord n).length)) :
    f (r+1)=true ∧ f (r+2)=false ∧ f (r+3)=false ∧ f (r+4)=false ∧ f (r+5)=true := by
  obtain ⟨p,h⟩ := prefix_marker n
  rw [h, List.length_append] at fit
  have suffix := ((fit_append ..).mp fit).2
  have pos : r + ((p.length + marker.length : Nat) : Int) - p.length = r+5 := by
    change r + ((p.length+5 : Nat) : Int) - p.length = r+5
    omega
  rw [pos] at suffix
  obtain ⟨h5,h4,h3,h2,h1,_⟩ := suffix
  rw [show r+5-1=r+4 by omega] at h4 h3 h2 h1
  rw [show r+4-1=r+3 by omega] at h3 h2 h1
  rw [show r+3-1=r+2 by omega] at h2 h1
  rw [show r+2-1=r+1 by omega] at h1
  exact ⟨h1,h2,h3,h4,h5⟩

private theorem first_gain (f : Row) (n w : Nat) (r : Int) (positive : 0<w)
    (fit : Fits f (sourceWord n) (r+(sourceWord n).length)) :
    Matches (next f) (w+3) (r+4) true ↔ Matches f w r true := by
  obtain ⟨g1,g2,g3,g4,g5⟩ := marker_at f n r fit
  obtain ⟨v,rfl⟩ : ∃ v, w=v+1 := ⟨w-1,by omega⟩
  have eqn := four f (r+4) v g4 (by rwa [show r+4+1=r+5 by omega])
  rw [show r+4-3=r+1 by omega, show r+4-2=r+2 by omega,
      show r+4-1=r+3 by omega, show r+4-4=r by omega] at eqn
  simpa [g1,g2,g3] using eqn

private theorem next_empty (f : Row) (z : Int) (empty : ∀ i, z<i → f i=false) :
    ∀ i, z+1<i → next f i=false := by
  intro i far
  unfold next
  rw [empty (i-1) (by omega), empty i (by omega), empty (i+1) (by omega)]
  rfl

/-- Every tick of the prescribed chain gains exactly three cells. The equivalence
at each width preserves both the matched cells and their first western mismatch. -/
theorem carry (x : Row) (n t w : Nat) (r : Int) (positive : 0<w)
    (empty : ∀ i, r+(sourceWord n).length<i → evol x t i=false)
    (fit : Fits (evol x t) (sourceWord n) (r+(sourceWord n).length)) :
    ∀ k : Nat, k ≤ n+1 → (Matches (evol x (t+k)) (w+3*k) (r+4*(k : Int)) true ↔
      Matches (evol x t) w r true) := by
  induction n generalizing t w r with
  | zero =>
    intro k hk
    have step := first_gain (evol x t) 0 w r positive fit
    have same : next (evol x t) = evol x (t+1) := by funext p; rfl
    rw [same] at step
    rcases (show k=0 ∨ k=1 by omega) with h | h
    · subst k; simp
    · subst k; simpa using step
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      let z := r + ((sourceWord (n+1)).length : Int)
      have east : z+1 = r+4+((sourceWord n).length : Int) := by
        dsimp [z]; rw [prefix_length, prefix_length]; omega
      have old : Fits (evol x t) (inverse false false (sourceWord n)) z :=
        ((fit_append ..).mp fit).1
      have fresh := inverse_correct (evol x t) (sourceWord n) z false false
        (empty _ (by change z<z+2; omega)) (empty _ (by change z<z+1; omega)) old
      rw [east] at fresh
      have white := next_empty (evol x t) z empty
      rw [east] at white
      have h := ih (t+1) (w+3) (r+4) (by omega) white fresh k (by omega)
      rw [show t+(k+1)=t+1+k by omega, show w+3*(k+1)=w+3+3*k by omega,
          show r+4*((k+1 : Nat) : Int)=r+4+4*(k : Int) by omega]
      exact h.trans (first_gain (evol x t) (n+1) w r positive fit)

private def paint : List Bool → Int → Row → Row
  | [], _, f => f
  | b::bs, z, f => fun p => if p=z then b else paint bs (z-1) f p

private theorem paint_out (w : List Bool) (z : Int) (f : Row) (p : Int)
    (outside : z<p ∨ p≤z-(w.length : Int)) : paint w z f p = f p := by
  induction w generalizing z with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, Int.natCast_succ] at outside
    simp only [paint, ite_eq_right (show p≠z by omega)]
    apply ih
    omega

private theorem agree_fit (f g : Row) (w : List Bool) (z : Int) (same : ∀ p, p≤z → f p=g p)
    (fit : Fits f w z) : Fits g w z := by
  induction w generalizing z with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨(same z (by omega)).symm.trans fit.1, ih (z-1) (fun p hp => same p (by omega)) fit.2⟩

private theorem paint_fits (w : List Bool) (z : Int) (f : Row) : Fits (paint w z f) w z := by
  induction w generalizing z with
  | nil => trivial
  | cons b bs ih =>
    constructor
    · simp [paint]
    · exact agree_fit _ _ bs (z-1) (fun p hp => by simp [paint, show p≠z by omega]) (ih (z-1))

/-- For every H>0 an explicit finite seed, supported entirely west of zero, produces
an exact (2+3k)-cell patch at every tick k≤H. The final patch ends at the fixed site -2. -/
theorem arbitrary_finite_seed (H : Nat) (positive : 0<H) :
    ∃ x : Row, (∀ p, p < -2-4*(H : Int) ∨ -(H : Int)<p → x p=false) ∧
      x (-(H : Int))=true ∧
      ∀ k : Nat, k≤H →
        Matches (evol x k) (2+3*k) (-2-4*(H : Int)+4*(k : Int)) true ∧
        ¬Matches (evol x k) (3+3*k) (-2-4*(H : Int)+4*(k : Int)) true := by
  obtain ⟨n,rfl⟩ : ∃ n, H=n+1 := ⟨H-1,by omega⟩
  let r : Int := -2-4*((n+1 : Nat) : Int)
  let z : Int := r+((sourceWord n).length : Int)
  let f : Row := fun p => decide (p=r)
  let x := paint (sourceWord n) z f
  have edge : z = -((n+1 : Nat) : Int) := by dsimp [z,r]; rw [prefix_length]; omega
  have fit : Fits (evol x 0) (sourceWord n) z := paint_fits ..
  have outside (p : Int) (hp : p<r ∨ z<p) : x p=false := by
    have len := prefix_length n
    have position : z<p ∨ p≤z-((sourceWord n).length : Int) := by dsimp [z] at *; omega
    rw [show x p= f p from paint_out _ _ _ _ position]
    apply decide_eq_false
    dsimp [z] at *; omega
  have atR : x r=true :=
    (paint_out (sourceWord n) z f r (Or.inr (by dsimp [z]; omega))).trans (decide_eq_true rfl)
  have m2 : Matches (evol x 0) 2 r true := by
    change Matches x 2 r true
    simp [Matches, scan, atR, outside (r-1) (Or.inl (by omega))]
  have m3 : ¬Matches (evol x 0) 3 r true := by
    change ¬Matches x 3 r true
    simp [Matches, scan, atR, outside (r-1) (Or.inl (by omega)), outside (r-1-1) (Or.inl (by omega))]
  have blackEdge : x z=true := by
    obtain ⟨v,h⟩ := first_black n
    have atEdge := fit
    rw [h] at atEdge
    exact atEdge.1
  refine ⟨x, fun p hp => outside p (by rw [edge]; exact hp), edge ▸ blackEdge, ?_⟩
  intro k hk
  have clear (p : Int) (hp : z<p) : evol x 0 p=false := outside p (Or.inr hp)
  have h2 := carry x n 0 2 r (by decide) clear fit k hk
  have h3 := carry x n 0 3 r (by decide) clear fit k hk
  simpa [r] using And.intro (h2.mpr m2) (fun h => m3 (h3.mp h))

end Rule30Submission.FiniteGrowth
