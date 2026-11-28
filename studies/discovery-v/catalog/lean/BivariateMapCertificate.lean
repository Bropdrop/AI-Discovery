import PolynomialMapCertificate
import BivariateRigidity
import Mathlib.Tactic.Ring

namespace GovernedDiscovery.BivariateMapCertificate
open GovernedDiscovery.PolynomialMapCertificate GovernedDiscovery.PolynomialRigidity
open GovernedDiscovery.BivariateRigidity
variable {R : Type*} [CommRing R]

def plus : List R → List R → List R
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::plus xs ys

theorem ofList_plus (xs ys : List R) : ofList (plus xs ys) = ofList xs + ofList ys := by
  induction xs generalizing ys with
  | nil => simp [plus,ofList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus,ofList]
    | cons y ys => simp [plus,ofList,ih]; ring

def scale (c : R) (xs : List R) := xs.map (fun x => c*x)

theorem ofList_scale (c : R) (xs : List R) : ofList (scale c xs) = Polynomial.C c * ofList xs := by
  induction xs with
  | nil => simp [scale,ofList]
  | cons x xs ih =>
    change Polynomial.C (c*x)+Polynomial.X*ofList (scale c xs) = _
    rw [ih]
    simp [ofList]; ring

def times : List R → List R → List R
  | [], _ => []
  | c::xs, ys => plus (scale c ys) (0::times xs ys)

theorem ofList_times (xs ys : List R) : ofList (times xs ys) = ofList xs * ofList ys := by
  induction xs with
  | nil => simp [times,ofList]
  | cons x xs ih =>
    simp only [times,ofList_plus,ofList_scale,ofList,ih,map_zero,zero_add]
    ring

def powers (xs : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => times (powers xs n) xs

theorem ofList_powers (xs : List R) (n : ℕ) : ofList (powers xs n) = (ofList xs)^n := by
  induction n with
  | zero => simp [powers,ofList]
  | succ n ih => simp [powers,ofList_times,ih,pow_succ]

def shifted (xs : List R) : ℕ → List R
  | 0 => xs
  | n+1 => 0::shifted xs n

theorem ofList_shifted (xs : List R) (n : ℕ) : ofList (shifted xs n) = Polynomial.X^n * ofList xs := by
  induction n with
  | zero => simp [shifted]
  | succ n ih => simp [shifted,ofList,ih,pow_succ]; ring

noncomputable def rowAt (rows : List (List R)) (i : ℕ) := ofList (rows[i]?.getD [])

def weightedSum (rows : List (List R)) (g : List R) (D : ℕ) : ℕ → List R
  | 0 => []
  | k+1 => plus (weightedSum rows g D k)
      (times (shifted (rows[k]?.getD []) k) (powers g (D-k)))

theorem ofList_weightedSum (rows : List (List R)) (g : List R) (D k : ℕ) :
    ofList (weightedSum rows g D k) =
      ∑ i ∈ Finset.range k, Polynomial.X^i * rowAt rows i * (ofList g)^(D-i) := by
  induction k with
  | zero => simp [weightedSum,ofList]
  | succ k ih =>
    simp [weightedSum,ofList_plus,ofList_times,ofList_powers,ofList_shifted,ih,
      Finset.sum_range_succ,rowAt]

def numerator (rows : List (List R)) (g : List R) (D : ℕ) :=
  plus (weightedSum rows g D (D+1)) (scale (-1) (powers g (D+1)))

theorem ofList_numerator (rows : List (List R)) (g : List R) (D : ℕ) :
    ofList (numerator rows g D) = rowEliminant (rowAt rows) (ofList g) D := by
  simp [numerator,ofList_plus,ofList_scale,ofList_powers,ofList_weightedSum,rowEliminant,sub_eq_add_neg]

theorem ofList_vanishing [DecidableEq R] (xs : List R)
    (h : (xs.all (fun a => decide (a=0))) = true) : ofList xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [ofList,h.1,ih h.2]

theorem certify_equal [DecidableEq R] (rows : List (List R)) (g : List R) (D : ℕ)
    (U : PowerSeries R) (hU : U = PowerSeries.X*rowValue (rowAt rows) D U)
    (hg : g[0]?.getD 0 = 1)
    (h : ((numerator rows g D).all (fun a => decide (a=0))) = true) :
    U = solution (ofList g) := by
  apply (row_equal_iff _ D hU (solution_equation _) (by simpa [coeff_ofList] using hg)).mpr
  rw [← ofList_numerator]
  exact ofList_vanishing _ h

theorem certify_first (rows : List (List R)) (g : List R) (D : ℕ)
    (U : PowerSeries R) (hU : U = PowerSeries.X*rowValue (rowAt rows) D U)
    (hg : g[0]?.getD 0 = 1) (j : ℕ) (c : R)
    (hp : ∀ i : Fin j, (numerator rows g D)[i.val]?.getD 0 = 0)
    (hd : (numerator rows g D)[j]?.getD 0 = c) :
    (∀ i ≤ j, PowerSeries.coeff i U = PowerSeries.coeff i (solution (ofList g))) ∧
    PowerSeries.coeff (j+1) U - PowerSeries.coeff (j+1) (solution (ofList g)) = c := by
  have ht := row_first_discrepancy (rowAt rows) D hU (solution_equation (ofList g))
    (by simpa [coeff_ofList] using hg) j
  simp only [← ofList_numerator,coeff_ofList] at ht
  obtain ⟨h1,h2⟩ := ht fun i hi => hp ⟨i,hi⟩
  exact ⟨h1,h2.trans hd⟩

end GovernedDiscovery.BivariateMapCertificate
