import Std

namespace A402459Divisors

private theorem parameter_mod (t : Nat) :
    3^(66*t + 33) % 52164 = 35559 := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [show 66*(t+1)+33 = 66*t+33+66 by omega,
        Nat.pow_add, Nat.mul_mod, ih]

private theorem family_algebra (k : Nat) :
    let T := 52164*k + 35559
    let x := 34911*k + 23799
    let y := 50787*k + 34621
    (2*y^2 + 1 = 2*x^2 + T^2) ∧ (T^2 ≤ 3*x^2) ∧
      (2*x^2 + 1 ≤ T^2) ∧ x^2 / 27 % 3 = 2 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp +arith [Nat.pow_two, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] <;> simp only [← Nat.mul_assoc] <;> omega
  · simp +arith [Nat.pow_two, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] <;> simp only [← Nat.mul_assoc] <;> omega
  · simp +arith [Nat.pow_two, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm] <;> simp only [← Nat.mul_assoc] <;> omega
  · have h : (34911*k+23799)^2 % 81 = 63 := by
      rw [Nat.pow_two, Nat.mul_mod]
      have hk : (34911*k+23799) % 81 = 66 := by omega
      rw [hk]
    omega

private theorem assemble {lo full x2 y2 S : Nat}
    (power : full = S) (lower : full = lo*3)
    (gap : 2*y2+1 = 2*x2+S) (lb : S ≤ 3*x2) (ub : 2*x2+1 ≤ S) :
    lo ≤ x2 ∧ x2 ≤ (full-1)/2 ∧ y2 = x2+(full-1)/2 := by omega

/-- For every length L = 132t+66, this square pair has a 2 in
the fourth ternary place from the right and satisfies the global size and gap. -/
theorem every_family_length (t : Nat) :
    let L := 132*t+66
    ∃ x y : Nat, 3^(L-1) ≤ x^2 ∧ x^2 ≤ (3^L-1)/2 ∧
      y^2 = x^2 + (3^L-1)/2 ∧ x^2 / 27 % 3 = 2 := by
  dsimp
  let T := 3^(66*t+33)
  let k := T/52164
  have ht : T = 52164*k+35559 := by
    have h : T%52164 = 35559 := parameter_mod t
    calc
      T = T%52164 + 52164*k := (Nat.mod_add_div T 52164).symm
      _ = _ := by rw [h, Nat.add_comm]
  have hp : 3^(132*t+66) = T^2 := by
    exact (congrArg (fun n : Nat => 3^n)
      (show 132*t+66 = (66*t+33)*2 by omega)).trans (Nat.pow_mul 3 _ _)
  have hp' : 3^(132*t+66) = 3^(132*t+65)*3 := by
    exact (congrArg (fun n : Nat => 3^n)
      (show 132*t+66 = (132*t+65)+1 by omega)).trans (Nat.pow_succ 3 _)
  obtain ⟨hgap,hlo,hhi,hdigit⟩ := family_algebra k
  have hs := hp.trans (congrArg (fun n : Nat => n^2) ht)
  obtain ⟨hl,hu,hg⟩ := assemble hs hp' hgap hlo hhi
  exact ⟨34911*k+23799,50787*k+34621,hl,hu,hg,hdigit⟩

#print axioms every_family_length

end A402459Divisors
