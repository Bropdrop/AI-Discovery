import Ruliology.CellularAutomata.Rule30Realization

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
