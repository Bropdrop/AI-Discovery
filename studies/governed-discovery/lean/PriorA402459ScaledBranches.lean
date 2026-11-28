import PriorA402459UnitBranches

namespace A402459.Local

/-- A root of a scaled square congruence has a unique branch r and a free digit block j. -/
theorem scaled_root_iff {a b m x : Nat} (hb : 0 < b) (hm : 0 < m) :
    (x < b^2*m ∧ x^2 % (b^2*m) = (b^2*a) % (b^2*m)) ↔
    ∃ r j : Nat, r < m ∧ r^2 % m = a % m ∧ j < b ∧ x = b*(r+m*j) := by
  have square_iff (u : Nat) :
      (b*u)^2 % (b^2*m) = (b^2*a) % (b^2*m) ↔ u^2 % m = a % m := by
    rw [Nat.mul_pow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      Nat.mul_left_cancel_iff (Nat.pow_pos hb)]
  have size_iff (u : Nat) : b*u < b^2*m ↔ u < b*m := by
    rw [show b^2*m = b*(b*m) by grind, Nat.mul_lt_mul_left hb]
  constructor
  · rintro ⟨small, square⟩
    have factor : b^2 ∣ b^2*m := Nat.dvd_mul_right _ _
    have dx2 : b^2 ∣ x^2 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [← Nat.mod_mod_of_dvd (x^2) factor, square, Nat.mod_mod_of_dvd _ factor]
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_mul_right _ _)
    obtain ⟨u, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dx2
    refine ⟨u%m, u/m, Nat.mod_lt _ hm, ?_, ?_, ?_⟩
    · rw [← Nat.pow_mod]
      exact (square_iff u).mp square
    · exact (Nat.div_lt_iff_lt_mul hm).mpr ((size_iff u).mp small)
    · rw [Nat.mod_add_div]
  · rintro ⟨r, j, rSmall, rSquare, jSmall, rfl⟩
    constructor
    · apply (size_iff _).mpr
      apply (Nat.div_lt_iff_lt_mul hm).mp
      simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt rSmall] using jSmall
    · apply (square_iff _).mpr
      rw [Nat.pow_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rSmall]
      exact rSquare

theorem scaled_root_parameters_unique {b m r s i j : Nat}
    (hb : 0 < b) (hm : 0 < m) (hr : r < m) (hs : s < m)
    (same : b*(r+m*i) = b*(s+m*j)) : r = s ∧ i = j := by
  have inner := Nat.mul_left_cancel hb same
  constructor
  · have := congrArg (fun v => v%m) inner
    simpa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using this
  · have := congrArg (fun v => v/m) inner
    simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs] using this

/-- For m=3^(s+1), the two branches p and q each give b distinct roots, by adjoining
j=0,...,b-1. For a square residue of 3-adic order 2v one takes b=3^v. -/
theorem scaled_two_families {a b : Nat} (ha : a%3 = 1) (hb : 0 < b) (s : Nat) :
    ∃ p q : Nat, p < 3^(s+1) ∧ q < 3^(s+1) ∧ p%3 = 1 ∧ q%3 = 2 ∧
      ∀ x : Nat,
        (x < b^2 * 3^(s+1) ∧ x^2 % (b^2 * 3^(s+1)) = (b^2*a) % (b^2 * 3^(s+1))) ↔
        ∃ j : Nat, j < b ∧
          (x = b*(p + 3^(s+1)*j) ∨ x = b*(q + 3^(s+1)*j)) := by
  obtain ⟨p,q, ps,qs,_,roots⟩ := exactly_two_unit_roots ha s
  have hp := (roots p).mpr (Or.inl rfl)
  have hq := (roots q).mpr (Or.inr rfl)
  refine ⟨p,q,hp.1,hq.1,ps,qs,?_⟩
  intro x
  rw [scaled_root_iff hb (Nat.pow_pos (by decide))]
  constructor
  · rintro ⟨r,j,hr,hs,hj,hx⟩
    refine ⟨j,hj,?_⟩
    rcases (roots r).mp ⟨hr,hs⟩ with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro ⟨j,hj,hx | hx⟩
    · exact ⟨p,j,hp.1,hp.2,hj,hx⟩
    · exact ⟨q,j,hq.1,hq.2,hj,hx⟩

#print axioms scaled_root_iff
#print axioms scaled_root_parameters_unique
#print axioms scaled_two_families
end A402459.Local
