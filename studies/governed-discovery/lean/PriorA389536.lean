import Mathlib.Data.Nat.Choose.Basic

/-!
# OEIS A389536
The ordinary generating function A begins with x and satisfies
x A(x) = A(x² + 2x³). Writing B = A/x and f = x²(1+2x) gives
B(x) = (1+2x) B(f(x)), and b(0) = 1. The contribution of b(k) to b(n)
is b(k) times the coefficient of x^(n-2k) in (1+2x)^(k+1).
The functions below construct the unique coefficients with these rules.

Source: Paul D. Hanna, OEIS A389536, https://oeis.org/A389536 .
-/
namespace GovernedDiscovery.Prior.A389536

/-- A single binomial-expansion contribution to the coefficient of x^n in B. -/
def term (b : Nat → Nat) (n k : Nat) : Nat :=
  b k * Nat.choose (k+1) (n-2*k) * 2^(n-2*k)

/-- Coefficients of B = A/x, starting at index zero. -/
def b : Nat → Nat
  | 0 => 1
  | n+1 => ((List.range ((n+1)/2+1)).map
      (term (fun k => if _h : k < n+1 then b k else 0) (n+1))).sum
termination_by n => n
decreasing_by omega

/-- OEIS A389536, whose first published index is one and whose a(1) is one. -/
def a : Nat → Nat
  | 0 => 0
  | n+1 => b n

/-- For n > 1, a(n) has residue two modulo four exactly at powers of two plus
one, and residue zero at every other index. -/
def Claim : Prop := ∀ n : Nat, 1 < n →
    ((∃ k : Nat, n = 2^k + 1) ∧ a n % 4 = 2) ∨
    ((¬∃ k : Nat, n = 2^k + 1) ∧ a n % 4 = 0)

end GovernedDiscovery.Prior.A389536

namespace GovernedDiscovery.Prior.A389536

private theorem step (n : Nat) (hn : 0 < n) :
    b n = ((List.range (n/2+1)).map (term b n)).sum := by
  cases n with
  | zero => omega
  | succ n =>
    rw [b]
    congr 1
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    have h : k < n+1 := by omega
    simp [term, h]

private theorem term_mod (n k : Nat) (h : 2*k+2 ≤ n) : term b n k % 4 = 0 := by
  unfold term
  rw [show n-2*k = (n-2*k-2)+2 by omega, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

private theorem prefix_mod (f : Nat → Nat) (m : Nat)
    (h : ∀ k, k < m → f k % 4 = 0) : ((List.range m).map f).sum % 4 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append_nat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    omega

private theorem last_mod (n : Nat) (hn : 0 < n) : b n % 4 = term b n (n/2) % 4 := by
  rw [step n hn, List.range_succ, List.map_append, List.sum_append_nat]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have := prefix_mod (term b n) (n/2) (fun k hk => term_mod n k (by omega))
  omega

private theorem even_step (m : Nat) (hm : 0 < m) : b (2*m) % 4 = b m % 4 := by
  rw [last_mod (2*m) (by omega)]
  simp [term]

private theorem odd_step (m : Nat) : b (2*m+1) % 4 = b m * (m+1) * 2 % 4 := by
  rw [last_mod (2*m+1) (by omega), show (2*m+1)/2 = m by omega]
  simp [term]

private theorem pow_double (m : Nat) : (∃ k : Nat, 2*m = 2^k) ↔ ∃ k : Nat, m = 2^k := by
  constructor
  · rintro ⟨k, h⟩
    cases k with
    | zero => simp at h; omega
    | succ k =>
      exact ⟨k, by rw [Nat.pow_succ] at h; omega⟩
  · rintro ⟨k, h⟩
    exact ⟨k+1, by rw [Nat.pow_succ]; omega⟩

private theorem odd_not_power (m : Nat) (hm : 0 < m) : ¬∃ k : Nat, 2*m+1 = 2^k := by
  rintro ⟨k, h⟩
  cases k with
  | zero => simp at h; omega
  | succ k => rw [Nat.pow_succ] at h; omega

private theorem pattern (n : Nat) (hn : 0 < n) :
    ((∃ k : Nat, n = 2^k) ∧ b n % 4 = 2) ∨ ((¬∃ k : Nat, n = 2^k) ∧ b n % 4 = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨m,h | h⟩ : ∃ m : Nat, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
    · subst n
      rw [pow_double, even_step m (by omega)]
      exact ih m (by omega) (by omega)
    · subst n
      cases m with
      | zero => exact Or.inl ⟨⟨0,rfl⟩, by rw [odd_step, b]⟩
      | succ m =>
        right
        refine ⟨odd_not_power _ (by omega), ?_⟩
        rw [odd_step]
        have prior := ih (m+1) (by omega) (by omega)
        have even : b (m+1) % 2 = 0 := by rcases prior with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
        obtain ⟨q,hq⟩ : ∃ q, b (m+1) = 2*q := ⟨b (m+1)/2, by omega⟩
        rw [hq]
        rw [show 2 * q * (m+1+1) * 2 = q * (m+1+1) * 4 by
          rw [show 4 = 2*2 by decide]; ac_rfl]
        exact Nat.mul_mod_left _ _

end GovernedDiscovery.Prior.A389536

open GovernedDiscovery.Prior.A389536

theorem GovernedDiscovery.Prior.A389536.solution : Claim := by
  intro n hn
  have eqv : (∃ k : Nat, n = 2^k+1) ↔ (∃ k : Nat, n-1 = 2^k) := by
    constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k,by omega⟩
  have ha : a n = b (n-1) := by
    cases n with
    | zero => omega
    | succ _ => rfl
  rw [eqv, ha]
  exact GovernedDiscovery.Prior.A389536.pattern _ (by omega)

#print axioms GovernedDiscovery.Prior.A389536.solution
