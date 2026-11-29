import Reservoir

namespace Rule30Submission.CheckerboardTransplant

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.CheckerboardGrowth Rule30Submission.FiniteGrowth

private theorem cone (x y : Row) (t : Nat) (p : Int)
    (same : ∀ q, p-t ≤ q → q ≤ p+t → x q=y q) : evol x t p=evol y t p := by
  induction t generalizing p with
  | zero => exact same p (by omega) (by omega)
  | succ t ih =>
    change rule (evol x t (p-1)) (evol x t p) (evol x t (p+1)) =
        rule (evol y t (p-1)) (evol y t p) (evol y t (p+1))
    rw [ih (p-1) (fun q h h' => same q (by omega) (by omega)),
        ih p (fun q h h' => same q (by omega) (by omega)),
        ih (p+1) (fun q h h' => same q (by omega) (by omega))]

private theorem scan_eq (x y : Row) (n : Nat) (r : Int) (b : Bool)
    (same : ∀ q, r-n < q → q ≤ r → x q=y q) : scan x n r b = scan y n r b := by
  induction n generalizing r b with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, same r (by omega) (by omega),
        ih (r-1) (!b) (fun q h h' => same q (by omega) (by omega))]

private theorem vacuum (t : Nat) (p : Int) : evol (fun _ => false) t p=false := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [evol, ih, ih, ih]; rfl

/-- The finite ancestor word has length 5H+3. Every completion realizes the chain.
For H≥2 the word already forces H-1 white readings at the center by itself. -/
theorem finite_word (H : Nat) (positive : 0<H) :
    ∃ x : Row, (∀ p, p < -2-4*(H : Int) ∨ -(H : Int)<p → x p=false) ∧
      ∀ y : Row, (∀ p, -4*(H : Int)-4≤p → p≤(H : Int)-2 → y p=x p) →
      (∀ k : Nat, k≤H →
        Matches (evol y k) (2+3*k) (-2-4*(H : Int)+4*(k : Int)) true ∧
        ¬Matches (evol y k) (3+3*k) (-2-4*(H : Int)+4*(k : Int)) true) ∧
      ∀ k : Nat, k+2≤H → evol y k 0=false := by
  obtain ⟨x, support, _, chain⟩ := arbitrary_finite_seed H positive
  refine ⟨x, support, ?_⟩
  intro y same
  constructor
  · intro k hk
    let r := -2-4*(H : Int)+4*(k : Int)
    have copy (n : Nat) (hn : n≤3+3*k) :
        scan (evol y k) n r true = scan (evol x k) n r true := by
      apply scan_eq
      intro q lower upper
      apply cone
      intro p left right
      dsimp [r] at lower upper
      apply same p <;> omega
    change scan (evol y k) _ r true=true ∧ ¬scan (evol y k) _ r true=true
    rw [copy (2+3*k) (by omega), copy (3+3*k) (by omega)]
    exact chain k hk
  · intro k hk
    have h := cone y (fun _ => false) k 0 (fun q l u =>
      (same q (by omega) (by omega)).trans (support q (Or.inr (by omega))))
    exact h.trans (vacuum k 0)

end Rule30Submission.CheckerboardTransplant
