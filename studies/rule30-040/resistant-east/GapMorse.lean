import Mathlib.Tactic

namespace Rule30Submission.GapMorse

def tm (n : Nat) : Bool :=
  if n = 0 then false else xor (decide (n%2=1)) (tm (n/2))
termination_by n

theorem tm_even (n : Nat) : tm (2*n) = tm n := by
  by_cases hn : n=0
  · simp [hn]
  rw [tm]
  simp [show 2*n≠0 by omega,show 2*n/2=n by omega]

theorem tm_odd (n : Nat) : tm (2*n+1) = !(tm n) := by
  rw [tm]
  simp [show (2*n+1)%2=1 by omega,show (2*n+1)/2=n by omega]

private theorem neighbors (i : Nat) (hi : i%2=0) : tm i ≠ tm (i+1) := by
  obtain ⟨u,hu⟩ : ∃u, i=2*u := ⟨i/2,by omega⟩
  rw [hu,tm_even,tm_odd]; cases tm u <;> decide

def copies (g : Nat → α) (i j n : Nat) := ∀ k < n, g (i+k)=g (j+k)

private theorem odd_flip (k : Nat) : decide ((k+1)%2=1) = !(decide (k%2=1)) := by
  by_cases hk : k%2=1
  · simp [hk,show (k+1)%2≠1 by omega]
  · simp [hk,show (k+1)%2=1 by omega]

/-- No two length-(p+1) blocks of Thue--Morse agree at displacement p. -/
theorem no_overlap (p : Nat) (hp : 0<p) (a : Nat) : ¬copies tm a (a+p) (p+1) := by
  induction p using Nat.strong_induction_on generalizing a with
  | h p ih =>
    intro eqs
    by_cases even : p%2=0
    · let q := p/2
      have pq : p=2*q := by dsimp [q]; omega
      apply ih q (by dsimp [q]; omega) (by dsimp [q]; omega) (a/2)
      intro k hk
      have e := eqs (2*k) (by omega)
      by_cases ha : a%2=0
      · rw [show a+2*k=2*(a/2+k) by omega,show a+p+2*k=2*(a/2+q+k) by omega,tm_even,tm_even] at e
        exact e
      · rw [show a+2*k=2*(a/2+k)+1 by omega,show a+p+2*k=2*(a/2+q+k)+1 by omega,tm_odd,tm_odd] at e
        simpa using congrArg Bool.not e
    · have step (k : Nat) (hk : k<p) : tm (a+k+1) = !(tm (a+k)) := by
        have diff : tm (a+k) ≠ tm (a+k+1) := by
          by_cases ha : (a+k)%2=0
          · exact neighbors _ ha
          · intro h
            apply neighbors (a+p+k) (by omega)
            have e₀ := eqs k (by omega)
            have e₁ := eqs (k+1) (by omega)
            simpa [Nat.add_assoc] using e₀.symm.trans (h.trans e₁)
        revert diff; cases tm (a+k) <;> cases tm (a+k+1) <;> decide
      have alt (k : Nat) (hk : k≤p) : tm (a+k) = xor (tm a) (decide (k%2=1)) := by
        induction k with
        | zero => simp
        | succ k ik =>
          rw [show a+(k+1)=a+k+1 by omega,step k (by omega),ik (by omega),odd_flip]
          cases tm a <;> cases decide (k%2=1) <;> rfl
      have flip := alt p (by omega)
      have same := eqs 0 (by omega)
      simp only [Nat.add_zero] at same
      rw [←same] at flip
      simp [show p%2=1 by omega] at flip

/-- No monochromatic triple: each run of three letters contains either requested bit. -/
theorem both (a : Nat) (b : Bool) : ∃ k < 3, tm (a+k)=b := by
  by_contra! h
  have opposite (k : Nat) (hk : k<3) : tm (a+k)=!b := by
    have x := h k hk
    revert x; cases tm (a+k) <;> cases b <;> decide
  apply no_overlap 1 (by decide) a
  intro k hk
  rw [opposite k (by omega),show a+1+k=a+(1+k) by omega,opposite (1+k) (by omega)]

/-- Derived gap word: 35555 for a false Thue--Morse bit, 53555 for a true bit. -/
def gap (n : Nat) : Nat := if n%5 = (tm (n/5)).toNat then 3 else 5

theorem values (n : Nat) : gap n = 3 ∨ gap n = 5 := by
  simp only [gap]; split <;> simp

theorem buffered (i j : Nat) (ij : i<j) (a : gap i=3) (b : gap j=3) : i+4≤j := by
  simp [gap] at a b
  by_cases same : i/5=j/5
  · rw [same] at a; omega
  · cases hi : tm (i/5) <;> cases hj : tm (j/5) <;> simp only [hi,hj,Bool.toNat_false,Bool.toNat_true] at a b <;> omega

private theorem atFive (a b : Nat) (h : gap (5*a)=gap (5*b)) : tm a=tm b := by
  simp only [gap, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0<5)] at h
  revert h; cases tm a <;> cases tm b <;> decide

private theorem markAt (a : Nat) (b : Bool) (t : tm a=b) : gap (5*a+b.toNat)=3 := by
  have hd : b.toNat<5 := by cases b <;> decide
  simp [gap,show (5*a+b.toNat)%5=b.toNat by omega,show (5*a+b.toNat)/5=a by omega,t]

private theorem residue (j : Nat) (h : gap j=3) : j%5 = 0 ∨ j%5 = 1 := by
  simp [gap] at h
  cases tm (j/5) <;> simp_all

/-- A sufficiently long gap-word match fixes the phase of its two five-letter tiles. -/
theorem sync (i j n : Nat) (hn : 16≤n) (eqs : copies gap i j n) : i%5=j%5 := by
  let a := (i+4)/5
  let r := 5*a-i
  have start : i+r=5*a := by dsimp [r,a]; omega
  have hr : r<5 := by dsimp [r,a]; omega
  have image (b : Bool) : (j+r+b.toNat)%5=0 ∨ (j+r+b.toNat)%5=1 := by
    obtain ⟨k,hk,hb⟩ := both a b
    have hv : b.toNat≤1 := by cases b <;> decide
    have e := eqs (r+5*k+b.toNat) (by omega)
    rw [show i+(r+5*k+b.toNat)=5*(a+k)+b.toNat by omega,markAt (a+k) b hb] at e
    have possible := residue _ e.symm
    omega
  have z := image false
  have o := image true
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at z o
  omega

/-- Equal gap blocks of length at least sixteen have bounded overlap. -/
theorem copy_bound (i j n : Nat) (ij : i<j) (eqs : copies gap i j n) :
    n≤15 ∨ n≤j-i+4 := by
  by_cases hn : n≤15
  · exact Or.inl hn
  right
  by_contra! long
  have hm := sync i j n (by omega) eqs
  let a := (i+4)/5
  let r := 5*a-i
  have start : i+r=5*a := by dsimp [r,a]; omega
  have hr : r<5 := by dsimp [r,a]; omega
  let h := (j-i)/5
  have hh : j=i+5*h := by dsimp [h]; omega
  apply no_overlap h (by dsimp [h]; omega) a
  intro k hk
  have e := eqs (r+5*k) (by omega)
  rw [show i+(r+5*k)=5*(a+k) by omega,show j+(r+5*k)=5*(a+h+k) by omega] at e
  exact atFive _ _ e

theorem no_early : ¬(∀ K, ∃ i j n : Nat, i<j ∧ copies gap i j n ∧ 5*j+K≤4*n) := by
  intro h
  obtain ⟨i,j,n,ij,eqs,limit⟩ := h 61
  have bound := copy_bound i j n ij eqs
  omega

end Rule30Submission.GapMorse
