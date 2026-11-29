import ReturnFront
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.EmptyWindow
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EmptyReturnFront

def mark (x : Row) := !(x 1 || x 2)

/-- One exact ledger entry, directly from the quadratic rule at a black-to-white launch. -/
theorem ledger (x : Row) (black : x 0 = true) (white : evol x 1 0 = false) :
    evol x 2 0 = !(xor (x (-2)) (mark x)) := by
  change rule (rule (x (-2)) (x (-1)) (x 0)) (evol x 1 0) (rule (x 0) (x 1) (x 2)) = _
  rw [black,white]
  simp only [mark]
  cases x (-2) <;> cases x (-1) <;> cases x 1 <;> cases x 2 <;> rfl

/-- Two visits suffice when the western bit agrees and the eastern vacancy differs. -/
theorem two_visits (x y : Row) (bx : x 0 = true) (by' : y 0 = true)
    (nx : evol x 1 0 = false) (ny : evol y 1 0 = false)
    (west : x (-2) = y (-2)) (east : mark x ≠ mark y) :
    evol x 2 0 ≠ evol y 2 0 := by
  rw [ledger x bx nx,ledger y by' ny,west]
  revert east; cases y (-2) <;> cases mark x <;> cases mark y <;> decide

/-- Consecutive entries in any even list of visits can be grouped into pairs. -/
def pairXor (f : Row → Bool) : List (Row × Row) → Bool
  | [] => false
  | (x,y)::rest => xor (xor (f x) (f y)) (pairXor f rest)

/-- Exact XOR balance on an arbitrary even selection of black-to-white visits.
There is no spacing condition and the eastern words may repeat. -/
theorem even_ledger (visits : List (Row × Row))
    (phase : ∀ p ∈ visits, (p.1 0 = true ∧ evol p.1 1 0 = false) ∧
      (p.2 0 = true ∧ evol p.2 1 0 = false)) :
    pairXor (fun x => evol x 2 0) visits =
      xor (pairXor (fun x => x (-2)) visits) (pairXor mark visits) := by
  induction visits with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨⟨bx,nx⟩,⟨by',ny⟩⟩ := phase (x,y) (by simp)
    have tail := ih (fun p hp => phase p (List.mem_cons_of_mem _ hp))
    simp only [pairXor,ledger x bx nx,ledger y by' ny,tail]
    exact (by decide +kernel : ∀ a b c d e f : Bool,
      xor (xor (!(xor a b)) (!(xor c d))) (xor e f) =
        xor (xor (xor a c) e) (xor (xor b d) f)) _ _ _ _ _ _

def parity₄ (a b c d : Bool) := xor (xor a b) (xor c d)

/-- An even western window with an odd number of eastern vacancies always
contains a two-visit certificate, regardless of their order or spacings. -/
theorem extract_pair (w z : Fin 4 → Bool)
    (hw : parity₄ (w 0) (w 1) (w 2) (w 3) = false)
    (hz : parity₄ (z 0) (z 1) (z 2) (z 3) = true) :
    ∃ i j, w i = w j ∧ z i ≠ z j := by
  by_contra! h
  have agree (i j : Fin 4) : w i = w j → z i = z j := fun a => h i j a
  have fail : ∀ a b c d e f g h : Bool,
      parity₄ a b c d = false → parity₄ e f g h = true →
      (a=b → e=f) → (a=c → e=g) → (a=d → e=h) →
      (b=c → f=g) → (b=d → f=h) → (c=d → g=h) → False := by decide +kernel
  exact fail _ _ _ _ _ _ _ _ hw hz (agree 0 1) (agree 0 2) (agree 0 3)
    (agree 1 2) (agree 1 3) (agree 2 3)

/-- A qualifying pair at ages a and a+nP yields an actual P-lag mismatch
between the two next-next center samples, including the earlier endpoint. -/
theorem singleton_lag_witness (a n P : Nat) (b : Nat) (gap : b = a+n*P)
    (black : cell a 0 = true ∧ cell b 0 = true)
    (white : cell (a+1) 0 = false ∧ cell (b+1) 0 = false)
    (west : cell a (-2) = cell b (-2)) (east : mark (cell a) ≠ mark (cell b)) :
    ∃ t, a+2 ≤ t ∧ t < b+2 ∧ cell (t+P) 0 ≠ cell t 0 := by
  have dif := two_visits (cell a) (cell b) black.1 black.2
    (by rw [restart]; exact white.1) (by rw [restart]; exact white.2) west east
  rw [restart,restart] at dif
  by_contra! eqs
  have chain (i : Nat) (bound : i ≤ n) : cell (a+2+i*P) 0 = cell (a+2) 0 := by
    induction i with
    | zero => simp
    | succ j ih =>
      have lt : j*P < n*P := by
        by_cases zero : P=0
        · subst P; simp_all
        · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc,eqs (a+2+j*P) (by omega) (by omega),ih (by omega)]
  exact dif ((show b+2=a+2+n*P by omega) ▸ (chain n (by omega)).symm)

/-- Packed measurements are binary center, next center, east 1, east 2, west -2,
and next-next center, in that order. -/
def reading (F : Nat → Int → Bool) (t : Nat) : Nat :=
  32*(F t 0).toNat + 16*(F (t+1) 0).toNat + 8*(F t 1).toNat +
  4*(F t 2).toNat + 2*(F t (-2)).toNat + (F (t+2) 0).toNat

private def packed (t : Nat) (p : Int) := (Rule30Window.row 84 t).testBit (84+p).toNat

private theorem read_packed (t : Nat) (bound : t+2 ≤ 84) : reading cell t = reading packed t := by
  have bit (s : Nat) (hs : s ≤ 84) (p : Int) (hp : -84 ≤ p) : cell s p = packed s p := by
    unfold packed
    rw [Rule30Window.row_testBit 84 s hs]
    exact congrArg (cell s) (by omega)
  unfold reading
  rw [bit t (by omega) 0 (by decide),bit (t+1) (by omega) 0 (by decide),
    bit t (by omega) 1 (by decide),bit t (by omega) 2 (by decide),
    bit t (by omega) (-2) (by decide),bit (t+2) (by omega) 0 (by decide)]

/-- An actual singleton example having a repeated eastern word and no 11. -/
theorem repeated_word_witness :
    [reading cell 39,reading cell 53,reading cell 67,reading cell 81] =
      [0b101001,0b100011,0b100110,0b100101] := by
  rw [read_packed 39 (by decide),read_packed 53 (by decide),read_packed 67 (by decide),read_packed 81 (by decide)]
  decide +kernel

end Rule30Submission.EmptyWindow
