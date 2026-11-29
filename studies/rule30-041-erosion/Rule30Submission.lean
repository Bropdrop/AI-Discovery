import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization

/-! Finite-seed growth and erosion. Problem 1 remains open. -/

/- Source: Growth.lean
https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Growth.lean
SHA256: ec30d476013cb56bc6e636320b4c7f12a1ab97c62b6931dd5e59fc43ba47f887 -/

namespace Rule30Submission.CheckerboardGrowth

open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Row := Int → Bool

def next (f : Row) (r : Int) : Bool := rule (f (r-1)) (f r) (f (r+1))

/-- Read west from r, starting with color b. The count is the number of cells. -/
def scan (f : Row) : Nat → Int → Bool → Bool
  | 0, _, _ => true
  | n+1, r, b => decide (f r = b) && scan f n (r-1) (!b)

abbrev Matches (f : Row) (n : Nat) (r : Int) (b : Bool) := scan f n r b = true

private theorem peel (f : Row) (n : Nat) (r : Int) (b : Bool) :
    Matches f (n+1) r b ↔ f r=b ∧ Matches f n (r-1) (!b) := by
  simp only [Matches, scan, Bool.and_eq_true, decide_eq_true_eq]

private theorem peel_two (f : Row) (n : Nat) (r : Int) :
    Matches f (n+2) r true ↔ f r=true ∧ f (r-1)=false ∧ Matches f n (r-2) true := by
  rw [peel, peel, show r-1-1 = r-2 by omega]
  rfl

private theorem peel_four (f : Row) (n : Nat) (r : Int) :
    Matches f (n+4) r true ↔ f r=true ∧ f (r-1)=false ∧ f (r-2)=true ∧ f (r-3)=false ∧
      Matches f n (r-4) true := by
  rw [peel_two f (n+2), peel_two, show r-2-1 = r-3 by omega, show r-2-2 = r-4 by omega]

/-- Once two neighboring input colors alternate, inverse reconstruction shifts the rest
of the test west by one. A black input endpoint supplies the same OR value on its own. -/
private theorem inverse_scan (f : Row) (n : Nat) (r : Int) (b : Bool)
    (color : f r=b) (gate : (f r || f (r+1))=true) :
    Matches (next f) n r b ↔ Matches f n (r-1) (!b) := by
  induction n generalizing r b with
  | zero => rfl
  | succ n ih =>
    rw [peel, peel]
    have head : next f r=b ↔ f (r-1)=!b := by
      unfold next rule
      rw [gate]
      cases f (r-1) <;> cases b <;> decide
    have rest (left : f (r-1)=!b) :
        Matches (next f) n (r-1) (!b) ↔ Matches f n (r-1-1) (!(!b)) := by
      apply ih _ _ left
      rw [show r-1+1=r by omega, left, color]
      cases b <;> rfl
    constructor
    · rintro ⟨h, m⟩
      exact ⟨head.mp h, (rest (head.mp h)).mp m⟩
    · rintro ⟨h, m⟩
      exact ⟨head.mpr h, (rest h).mpr m⟩

/-- At a black endpoint the current width decreases by exactly one on the following tick. -/
theorem hold (f : Row) (r : Int) (n : Nat) (black : f r=true) :
    Matches (next f) n r true ↔ Matches f (n+1) r true := by
  rw [peel, inverse_scan f n r true black (by rw [black]; rfl)]
  simp [black]

/-- Each row lists the possible inputs, west to east, for the output word 0101. -/
private theorem table : ∀ a b c d e f : Bool,
    (rule a b c=false ∧ rule b c d=true ∧ rule c d e=false ∧ rule d e f=true) ↔
    a=true ∧ (if e then b=false ∧ c=true ∧ d=false
              else if f then b=true ∧ c=false ∧ d=false
              else b=false ∧ c=true ∧ d=true) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem tail_equivalence (f : Row) (r : Int) (n : Nat) :
    Matches (next f) (n+4) r true ↔
    (if f r then f (r-3)=false ∧ f (r-2)=true ∧ f (r-1)=false
     else if f (r+1) then f (r-3)=true ∧ f (r-2)=false ∧ f (r-1)=false
     else f (r-3)=false ∧ f (r-2)=true ∧ f (r-1)=true) ∧
    Matches f (n+1) (r-4) true := by
  rw [peel_four]
  have finitePart :
      (next f r=true ∧ next f (r-1)=false ∧ next f (r-2)=true ∧ next f (r-3)=false) ↔
      f (r-4)=true ∧ (if f r then f (r-3)=false ∧ f (r-2)=true ∧ f (r-1)=false
                       else if f (r+1) then f (r-3)=true ∧ f (r-2)=false ∧ f (r-1)=false
                       else f (r-3)=false ∧ f (r-2)=true ∧ f (r-1)=true) := by
    unfold next
    rw [show r-1-1=r-2 by omega, show r-1+1=r by omega,
        show r-2-1=r-3 by omega, show r-2+1=r-1 by omega,
        show r-3-1=r-4 by omega, show r-3+1=r-2 by omega]
    constructor
    · rintro ⟨h0,h1,h2,h3⟩
      exact (table ..).mp ⟨h3,h2,h1,h0⟩
    · intro h
      obtain ⟨h3,h2,h1,h0⟩ := (table ..).mpr h
      exact ⟨h0,h1,h2,h3⟩
  constructor
  · rintro ⟨h0,h1,h2,h3,rest⟩
    obtain ⟨black, localWord⟩ := finitePart.mp ⟨h0,h1,h2,h3⟩
    exact ⟨localWord, (hold f (r-4) n black).mp rest⟩
  · rintro ⟨localWord, old⟩
    have black := ((peel ..).mp old).1
    obtain ⟨h0,h1,h2,h3⟩ := finitePart.mpr ⟨black, localWord⟩
    exact ⟨h0,h1,h2,h3,(hold f (r-4) n black).mpr old⟩

/-- A 100 at the eastern end copies the patch two sites east, gaining one cell. -/
theorem two (f : Row) (r : Int) (n : Nat) (white : f r=false) (east : f (r+1)=false) :
    Matches (next f) (n+4) r true ↔ f (r-1)=true ∧ Matches f (n+3) (r-2) true := by
  rw [tail_equivalence, white, east, peel_two f (n+1) (r-2),
      show r-2-1=r-3 by omega, show r-2-2=r-4 by omega]
  constructor
  · rintro ⟨⟨h3,h2,h1⟩,rest⟩
    exact ⟨h1,h2,h3,rest⟩
  · rintro ⟨h1,h2,h3,rest⟩
    exact ⟨⟨h3,h2,h1⟩, rest⟩

/-- A 10001 copies the patch four sites east, gaining three cells. -/
theorem four (f : Row) (r : Int) (n : Nat) (white : f r=false) (east : f (r+1)=true) :
    Matches (next f) (n+4) r true ↔
    (f (r-3)=true ∧ f (r-2)=false ∧ f (r-1)=false) ∧ Matches f (n+1) (r-4) true := by
  rw [tail_equivalence, white, east]
  rfl

/-- Both gains need 10 immediately to the east of their parent endpoint. -/
def blocked (f : Row) (r : Int) : Nat := if f (r+1) && !(f (r+2)) then 0 else 1

private theorem blocked_le (f : Row) (r : Int) : blocked f r ≤ 1 := by
  unfold blocked
  split <;> decide

/-- A two-site gain forces the next row's eastern pair to be 00, 01, or 11. -/
theorem after_two (f : Row) (r : Int) (white : f r=false) (east : f (r+1)=false) :
    blocked (next f) r = 1 := by
  unfold blocked next
  rw [show r+1-1=r by omega, show r+1+1=r+2 by omega,
      show r+2-1=r+1 by omega, white, east]
  cases f (r+2) <;> cases f (r+2+1) <;> rfl

/-- Count genuine four-site gains along the unique backwards path. Stop when fewer than
four alternating cells are present. The recursion inspects a fixed-size neighborhood. -/
def fourCount (x : Row) : Nat → Int → Nat
  | 0, _ => 0
  | t+1, r =>
    if scan (evol x (t+1)) 4 r true then
      if evol x t r then fourCount x t r
      else if evol x t (r+1) then fourCount x t (r-4) + 1
      else fourCount x t (r-2)
    else 0

/-- In the singleton's western half, each counted 10001 can pay for at most three
additional cells. The final unmatched 100 accounts for at most one more. -/
theorem singleton_bound (t : Nat) (r : Int) (n : Nat) (west : r ≤ -2)
    (h : Matches (evol seed t) n r true) :
    n ≤ 3 + 3 * fourCount seed t r + blocked (evol seed t) r := by
  induction t generalizing n r with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have atR := ((peel ..).mp h).1
      have empty : evol seed 0 r=false := by
        change decide (r=0)=false
        exact decide_eq_false (by omega)
      rw [empty] at atR
      contradiction
  | succ t ih =>
    by_cases small : n < 4
    · omega
    obtain ⟨m, rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
    let f := evol seed t
    have child : Matches (next f) (m+4) r true := h
    obtain ⟨v0,v1,v2,v3,_⟩ := (peel_four ..).mp child
    have observed : scan (evol seed (t+1)) 4 r true=true :=
      (peel_four (next f) 0 r).mpr ⟨v0,v1,v2,v3,rfl⟩
    have oldPenalty := blocked_le f r
    cases hr : f r with
    | true =>
      have old := (hold f r (m+4) hr).mp child
      have bound := ih r (m+4+1) west old
      have count : fourCount seed (t+1) r = fourCount seed t r := by
        rw [fourCount, observed]
        change (if f r then _ else _) = _
        rw [hr]; rfl
      change m+4+1 ≤ 3 + 3 * fourCount seed t r + blocked f r at bound
      rw [count]
      omega
    | false =>
      cases he : f (r+1) with
      | false =>
        obtain ⟨marker,old⟩ := (two f r m hr he).mp child
        have bound := ih (r-2) (m+3) (by omega) old
        have ready : blocked f (r-2)=0 := by
          unfold blocked
          rw [show r-2+1=r-1 by omega, show r-2+2=r by omega, hr, marker]
          rfl
        have count : fourCount seed (t+1) r = fourCount seed t (r-2) := by
          rw [fourCount, observed]
          change (if f r then _ else if f (r+1) then _ else _) = _
          rw [hr, he]; rfl
        change m+3 ≤ 3 + 3 * fourCount seed t (r-2) + blocked f (r-2) at bound
        rw [ready] at bound
        change m+4 ≤ 3 + 3 * fourCount seed (t+1) r + blocked (next f) r
        rw [count, after_two f r hr he]
        omega
      | true =>
        obtain ⟨⟨marker,zero,_⟩,old⟩ := (four f r m hr he).mp child
        have bound := ih (r-4) (m+1) (by omega) old
        have ready : blocked f (r-4)=0 := by
          unfold blocked
          rw [show r-4+1=r-3 by omega, show r-4+2=r-2 by omega, marker, zero]
          rfl
        have count : fourCount seed (t+1) r = fourCount seed t (r-4) + 1 := by
          rw [fourCount, observed]
          change (if f r then _ else if f (r+1) then _ else _) = _
          rw [hr, he]; rfl
        change m+1 ≤ 3 + 3 * fourCount seed t (r-4) + blocked f (r-4) at bound
        rw [ready] at bound
        rw [count]
        omega

end Rule30Submission.CheckerboardGrowth

/- Source: Reservoir.lean
https://github.com/Bropdrop/AI-Discovery/blob/43839a9483616afb1669d38e4ee560f4f18e35bd/studies/rule30-040/checkerboard-growth/Reservoir.lean
SHA256: 40be5eb6db6007eead824528d076e904607de456089bd204f72279b530362a65 -/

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

/- Source: ErosionControl.lean
new addendum in this investigation
SHA256: 9c960c793308e4a03d1f8abece64e70ee486bc7aea91607c5272b91e6c43e47b -/

/-!
An unbounded finite-seed control for retaining checkerboard growth.
The seed depends on H. This is not a claim about the singleton.
-/

namespace Rule30Submission.CheckerboardErosionControl

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth

def Exact (f : Row) (w : Nat) (r : Int) : Prop :=
  Matches f w r true ∧ ¬ Matches f (w+1) r true

private theorem black_of_match (f : Row) (w : Nat) (r : Int)
    (pos : 0<w) (fit : Matches f w r true) : f r=true := by
  obtain ⟨v,rfl⟩ : ∃ v, w=v+1 := ⟨w-1,by omega⟩
  simp only [Matches, scan, Bool.and_eq_true, decide_eq_true_eq] at fit
  exact fit.1

/-- At a fixed black endpoint the exact width decreases by one every tick,
all the way to zero, independently of the eastern exterior. -/
theorem exact_erosion (x : Row) (t w : Nat) (r : Int)
    (start : Exact (evol x t) w r) :
    ∀ k, k≤w → Exact (evol x (t+k)) (w-k) r := by
  intro k
  induction k with
  | zero => intro _; simpa using start
  | succ k ih =>
    intro bound
    obtain ⟨fit,miss⟩ := ih (by omega)
    have on := black_of_match (evol x (t+k)) (w-k) r (by omega) fit
    have same : next (evol x (t+k)) = evol x (t+(k+1)) := by
      funext p
      rw [show t+(k+1)=(t+k)+1 by omega]
      rfl
    have length : w-(k+1)+1=w-k := by omega
    constructor
    · have h := (hold (evol x (t+k)) r (w-(k+1)) on).mpr
        (by simpa only [length] using fit)
      simpa only [same] using h
    · intro h
      rw [←same] at h
      have old := (hold (evol x (t+k)) r (w-(k+1)+1) on).mp h
      apply miss
      simpa only [length] using old

/-- For each H>0 a finite seed first has the certified H-step growth chain,
then loses all but four cells at the same fixed endpoint -2. There is no
uniform retained-width lower bound from the size of an earlier patch. -/
theorem arbitrary_growth_then_four (H : Nat) (positive : 0<H) :
    ∃ x : Row,
      (∀ p, p < -2-4*(H : Int) ∨ -(H : Int)<p → x p=false) ∧
      x (-(H : Int))=true ∧
      (∀ k, k≤H → Exact (evol x k) (2+3*k)
        (-2-4*(H : Int)+4*(k : Int))) ∧
      Exact (evol x (4*H-2)) 4 (-2) := by
  obtain ⟨x,finite,edge,growth⟩ :=
    Rule30Submission.FiniteGrowth.arbitrary_finite_seed H positive
  have peak : Exact (evol x H) (2+3*H) (-2) := by
    simpa only [Exact, show 2+3*H+1=3+3*H by omega,
      show (-2 : Int)-4*(H : Int)+4*(H : Int) = -2 by omega]
      using growth H (Nat.le_refl _)
  have late := exact_erosion x H (2+3*H) (-2) peak (3*H-2) (by omega)
  refine ⟨x,finite,edge,?_,?_⟩
  · intro k hk
    simpa only [Exact, show 2+3*k+1=3+3*k by omega] using growth k hk
  · simpa only [show H+(3*H-2)=4*H-2 by omega,
      show 2+3*H-(3*H-2)=4 by omega] using late

end Rule30Submission.CheckerboardErosionControl

