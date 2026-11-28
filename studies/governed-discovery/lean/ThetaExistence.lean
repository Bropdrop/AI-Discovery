import FactorProducts

/-!
# Existence and uniqueness for the two normalized theta products

The coefficient of degree n in the defining product has the form R − 2 Fₙ,
where R depends only on degrees below n. It is even, by the product congruence.
Reciprocity then determines Gₙ with coefficient one. These two recursions yield
integer coefficients without an integrality assumption on any input sequence.
-/

namespace GeneralizedParity.Products

private theorem conv_right_below (a b B : Series) (n : Nat)
    (h : ∀ i, i < n → b i = B i) :
    conv a b n + a 0 * B n = conv a B n + a 0 * b n := by
  unfold conv
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons, Nat.sub_zero]
  have e : (List.range n).map (fun i => a (i+1) * b (n-(i+1))) =
      (List.range n).map (fun i => a (i+1) * B (n-(i+1))) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [h _ (by omega)]
  simp only [Nat.succ_eq_add_one]
  rw [e]
  omega

/-- Data available before the next coefficient is computed. -/
private def before (n : Nat) (a : Series) : Series := fun i => if i<n then a i else 0

private def step (n : Nat) (p : Nat → Int × Int) : Int × Int :=
  let m := n+1
  let f : Series := fun i => (p i).1
  let g : Series := fun i => (p i).2
  let next := product m f g m / 2
  let fNew : Series := fun i => if i=m then next else f i
  (next, -conv fNew g m)

private def coeffPair : Nat → Int × Int
  | 0 => (1,1)
  | n+1 => step n (fun i => if _h : i<n+1 then coeffPair i else (0,0))
termination_by n => n

/-- Normalized integer coefficients in OEIS A268300. -/
def thetaF (n : Nat) : Int := (coeffPair n).1

/-- Normalized integer coefficients in OEIS A268301. -/
def thetaG (n : Nat) : Int := (coeffPair n).2

theorem theta_zero : thetaF 0 = 1 ∧ thetaG 0 = 1 := by
  simp [thetaF,thetaG,coeffPair]

private theorem coeff_step (n : Nat) :
    let m := n+1
    let f := before m thetaF
    let g := before m thetaG
    let k := product m f g m / 2
    thetaF m = k ∧ thetaG m = -conv (fun i => if i=m then k else f i) g m := by
  dsimp only
  let p := fun i => if h : i < n+1 then coeffPair i else (0,0)
  have e : coeffPair (n+1) = step n p := by rw [coeffPair]
  have a : (fun i => (p i).1) = before (n+1) thetaF := by
    funext i
    by_cases hi : i<n+1 <;> simp [p, before,thetaF,hi]
  have b : (fun i => (p i).2) = before (n+1) thetaG := by
    funext i
    by_cases hi : i<n+1 <;> simp [p, before,thetaG,hi]
  change (coeffPair (n+1)).1 = _ ∧ (coeffPair (n+1)).2 = _
  rw [e]
  unfold step
  rw [a, b]
  exact ⟨rfl,rfl⟩

theorem theta_equation : equation thetaF thetaG := by
  intro d
  cases d with
  | zero => simp [product,delta,theta_zero.1]
  | succ n =>
    let m := n+1
    let f := before m thetaF
    let g := before m thetaG
    have e := product_congr_below thetaF thetaG f g m m
      (by intro i hi; simp [f,before,hi]) (by intro i hi; simp [g,before,hi])
    have z : f m=0 := by simp [f,before]
    have k : thetaF m = product m f g m / 2 := (coeff_step n).1
    have even := product_mod_four m n f g (by dsimp [m]; omega)
    change product m f g m % 4 = (-2 * f m - 2 * g n) % 4 at even
    change product m thetaF thetaG m = 0
    omega

theorem theta_reciprocal : reciprocal thetaF thetaG := by
  intro d
  cases d with
  | zero => simp [conv,delta,theta_zero.1,theta_zero.2]
  | succ n =>
    let m := n+1
    let f := before m thetaF
    let g := before m thetaG
    let k := product m f g m / 2
    let fNew : Series := fun i => if i=m then k else f i
    have hf : thetaF m=k := (coeff_step n).1
    have hg : thetaG m= -conv fNew g m := (coeff_step n).2
    have ce : conv thetaF g m = conv fNew g m := by
      apply conv_congr_le
      · intro i hi
        by_cases h : i=m
        · subst i; simp [fNew,hf]
        · simp [fNew,f,before,h,show i<m by omega]
      · simp
    have e := conv_right_below thetaF thetaG g m (by intro i hi; simp [g,before,hi])
    have hgm : g m=0 := by simp [g,before]
    rw [theta_zero.1, hgm,ce] at e
    change conv thetaF thetaG m = 0
    omega

/-- Any integral solution of the two source equations is this normalized pair. -/
theorem theta_unique (F G : Series) (he : equation F G) (hr : reciprocal F G) :
    F = thetaF ∧ G = thetaG := by
  have paired : ∀ n, F n = thetaF n ∧ G n = thetaG n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have pe := product_congr_below F G thetaF thetaG n n
        (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2)
      rw [he n, theta_equation n] at pe
      have fn : F n = thetaF n := by omega
      have ce : conv F G n = conv thetaF G n := by
        apply conv_congr_le
        · intro i hi
          by_cases eq : i=n
          · simpa [eq] using fn
          · exact (ih i (by omega)).1
        · simp
      have re := conv_right_below thetaF G thetaG n (fun i hi => (ih i hi).2)
      rw [theta_zero.1, ←ce, hr n, theta_reciprocal n] at re
      exact ⟨fn, by omega⟩
  exact ⟨funext (fun n => (paired n).1), funext (fun n => (paired n).2)⟩

/-- Unconditional support theorem for the constructed A268300 coefficients. -/
theorem thetaF_parity (n : Nat) : thetaF n % 2 = 1 ↔ n=0 ∨ ∃ k : Nat, n=2^k :=
  a268300_parity thetaF thetaG theta_equation theta_reciprocal n

/-- Unconditional support theorem for the constructed A268301 coefficients. -/
theorem thetaG_parity (n : Nat) : thetaG n % 2 = 1 ↔ ∃ k : Nat, n+1=2^k :=
  a268301_parity thetaF thetaG theta_equation theta_reciprocal n

end GeneralizedParity.Products
