import GraphNecessary
import Ruliology.CellularAutomata.Rule30MaskedJen

namespace Rule30Submission.GraphAncestry
open Ruliology.CellularAutomata Rule30Jen Rule30MaskedJen

/-- For an n-periodic center clock, if R consecutive n-blocks of the
actual mask all agree starting at absolute age S, then R*n < S+2*n. -/
theorem run_bound (n S R : Nat) (pos : 0<n)
    (center : ∀t,S≤t → cell (t+n) 0=cell t 0) (B : Nat→Bool)
    (run : ∀j<R, ∀i<n, orCol 0 (S+n*j+i)=B i) : R*n<S+2*n := by
  by_contra! long
  apply window_jen (t₁:=S) (t₂:=S+n) (by omega)
  · intro s _
    rw [show S+n+s=S+s+n by omega,center (S+s) (by omega)]
  · intro s short
    let j:=s/n
    let i:=s%n
    have split_ : n*j+i=s := Nat.div_add_mod s n
    have small : i<n := Nat.mod_lt s pos
    have cap : j+1<R := by
      have weight : n*(j+1)<n*R := by rw [Nat.mul_succ,Nat.mul_comm n R]; omega
      exact Nat.lt_of_mul_lt_mul_left weight
    have a:=run j (by omega) i small
    have b:=run (j+1) cap i small
    rw [Nat.mul_succ] at b
    rw [show S+s=S+n*j+i by omega,show S+n+s=S+(n*j+n)+i by omega,a,b]

/-- Any clock branching witness choosing the exceptional block exactly at
indices 4^k has stretches of identically labelled blocks too long to be
the actual singleton mask. No statement about the other branchings follows. -/
theorem excludes_marker (n S T : Nat) (pos : 0<n)
    (center : ∀t,T≤t → cell (t+n) 0=cell t 0) (A B : Nat→Bool) :
    ¬∀j i,i<n → orCol 0 (S+n*j+i) = (if GraphLock.marker j then A i else B i) := by
  classical
  intro candidate
  let k := S+T+5
  let b:=4^k
  have growing : k<b := (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_left (by decide : 2≤4) k)
  have big : S+4<b ∧ T<b := by dsimp [k] at growing; omega
  have interval (j : Nat) (cap : j<2*b) : GraphLock.marker (b+1+j)=false := by
    apply decide_eq_false
    rintro ⟨h,e⟩
    by_cases low : h≤k
    · have w:=Nat.pow_le_pow_right (n:=4) (by decide) low; change 4^h≤b at w; omega
    · have w:=Nat.pow_le_pow_right (n:=4) (by decide) (show k+1≤h by omega)
      rw [Nat.pow_succ] at w; change b*4≤4^h at w; omega
  have mult : b≤n*b := Nat.le_mul_of_pos_left _ pos
  have too := run_bound n (S+n*(b+1)) (2*b) pos
    (fun t ht=>center t (by rw [Nat.mul_succ] at ht; omega)) B (fun j cap i inside=>by
      have from_:=candidate (b+1+j) i inside
      rw [interval j cap] at from_
      simpa only [Nat.mul_add,Nat.add_assoc,Bool.false_eq_true,ite_false] using from_)
  have sroom : S≤(b-3)*n := (show S≤b-3 by omega).trans (Nat.le_mul_of_pos_right _ pos)
  have enough : 3*n≤n*b := (Nat.mul_le_mul_right n (show 3≤b by omega)).trans_eq (Nat.mul_comm b n)
  rw [Nat.sub_mul,Nat.mul_comm b n] at sroom
  rw [Nat.mul_assoc,Nat.mul_comm b n,Nat.mul_succ] at too
  omega

end Rule30Submission.GraphAncestry
