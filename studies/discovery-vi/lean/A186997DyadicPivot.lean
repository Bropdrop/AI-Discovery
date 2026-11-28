import A186997TailOrders

/-! Strict 2-adic separation at the dyadic cutoffs in the Catalan summands. -/
namespace GovernedDiscovery.A186997.TailOrders
open GovernedDiscovery.Hanna

private theorem increasing (h r a d : ℕ) (hr : r≤1) (hd : a+d<h) :
    orderAt h r a+ones (a+d) ≤ orderAt h r (a+d)+ones a := by
  induction d with
  | zero => simp
  | succ d ih =>
    have b := adjacent h r (a+d) hr (by omega)
    have c := ih (by omega)
    rw [show a+d.succ=a+d+1 by omega]
    omega

private theorem consecutive (h i : ℕ) (hi : i+2<h) :
    1≤v₂ (h-i-1)+v₂ (h-i-2) := by
  by_cases dv : 2∣h-i-1
  · have e : 1≤v₂ (h-i-1) := (Nat.prime_two.pow_dvd_iff_le_factorization
        (by omega : h-i-1≠0)).mp (by simpa using dv)
    omega
  · have e : 1≤v₂ (h-i-2) := (Nat.prime_two.pow_dvd_iff_le_factorization
        (by omega : h-i-2≠0)).mp (by change 2∣h-i-2;omega)
    omega

private theorem strict_after_two (h r a i : ℕ) (hr : r≤1) (ha : a+2 ≤ i) (hi : i<h) :
    orderAt h r a+ones i < orderAt h r i+ones a := by
  have e := adjacent h r a hr (by omega)
  have f := adjacent h r (a+1) hr (by omega)
  have g := consecutive h a (by omega)
  rw [show h-(a+1)-1=h-a-2 by omega,show a+1+1=a+2 by omega] at f
  have m := increasing h r (a+2) (i-(a+2)) hr (by omega)
  rw [show a+2+(i-(a+2))=i by omega] at m
  omega

private theorem ones_pow (e : ℕ) : ones (2^e)=1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ',ones_double,ih]

private theorem ones_after_pow (e : ℕ) (he : 0<e) : ones (2^e+1)=2 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ',ones_double_plus_one,ones_pow]

/-- After a dyadic cutoff of length 2^e, e≥1, the first omitted term has
strictly smaller order than every other omitted term in the same degree. -/
theorem dyadic_strict (h r e i : ℕ) (hr : r≤1) (he : 0<e) (lo : 2^e < i) (hi : i<h) :
    orderAt h r (2^e) < orderAt h r i := by
  have positive : 0<2^e := by positivity
  have small := ones_pow e
  by_cases next : i=2^e+1
  · subst i
    have a := adjacent h r (2^e) hr hi
    rw [small,ones_after_pow e he] at a
    omega
  · have a := strict_after_two h r (2^e) i hr (by omega) hi
    have p := cat_val (i-1)
    rw [show i-1+1=i by omega] at p
    omega

#print axioms dyadic_strict
end GovernedDiscovery.A186997.TailOrders
