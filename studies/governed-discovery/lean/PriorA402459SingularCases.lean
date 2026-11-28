import PriorA402459ScaledBranches

namespace A402459.Local

/-- At modulus t*b², where t=1 or t=3, the square-zero residues are exactly the b
multiples of t*b indexed by j<b. Take b=3^floor(k/2) to handle either parity of k. -/
theorem zero_square_roots {x b t : Nat} (hb : 0 < b) (shape : t = 1 ∨ t = 3) :
    (x < b^2*t ∧ x^2 % (b^2*t) = 0) ↔ ∃ j < b, x = b*(t*j) := by
  have ht : 0 < t := by omega
  rw [show (0 : Nat) = (b^2*0) % (b^2*t) by simp, scaled_root_iff hb ht]
  have zero_root {r : Nat} (hr : r < t) (hr2 : r^2 % t = 0 % t) : r = 0 := by
    rcases shape with rfl | rfl
    · omega
    · have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases cases with rfl | rfl | rfl
      · rfl
      · contradiction
      · contradiction
  constructor
  · rintro ⟨r,j,rSmall,rSquare,jSmall,hx⟩
    rw [zero_root rSmall rSquare, Nat.zero_add] at hx
    exact ⟨j,jSmall,hx⟩
  · rintro ⟨j,jSmall,hx⟩
    exact ⟨0,j,ht,by simp,jSmall,by simpa using hx⟩

/-- A nonzero digit at an odd position, preceded by zeros, is incompatible with
being a square locally. Here b=3^v for a digit at position 2v+1. -/
theorem odd_order_obstruction {x b u : Nat} (hb : 0 < b) (hu : u % 3 ≠ 0) :
    ¬ (x < b^2*9 ∧ x^2 % (b^2*9) = (b^2*(3*u)) % (b^2*9)) := by
  rw [scaled_root_iff hb (by decide : 0 < 9)]
  rintro ⟨r, _, rSmall, rSquare, _, _⟩
  have target : (3*u) % 9 = 3*(u%3) := Nat.mul_mod_mul_left 3 u 3
  rw [target] at rSquare
  have residue : u%3 = 1 ∨ u%3 = 2 := by omega
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases residue with h|h <;> rw [h] at rSquare <;> contradiction

#print axioms zero_square_roots
#print axioms odd_order_obstruction
end A402459.Local
