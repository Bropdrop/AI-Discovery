import Mathlib.Tactic
import Ruliology.CellularAutomata.Rule30MaskedJen

namespace Rule30Submission.WesternWindow
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen

private theorem cone (a b r : Nat) (p : Int)
    (same : ∀ x, p-(r:Int) ≤ x → x ≤ p+r → cell a x = cell b x) :
    cell (a+r) p = cell (b+r) p := by
  induction r generalizing p with
  | zero => simpa using same p (by omega) (by omega)
  | succ r ih =>
    change rule (cell (a+r) (p-1)) (cell (a+r) p) (cell (a+r) (p+1)) =
      rule (cell (b+r) (p-1)) (cell (b+r) p) (cell (b+r) (p+1))
    rw [ih (p-1) (fun x hl hr => same x (by omega) (by omega)),
      ih p (fun x hl hr => same x (by omega) (by omega)),
      ih (p+1) (fun x hl hr => same x (by omega) (by omega))]

/-- An arbitrary strip of 2P consecutive sites, beginning K cells in from the older
western front, cannot return to its original word at every one of the first
floor((K+2P-1)/P)+1 sampled multiples of P. No temporal periodicity is assumed. -/
theorem sampled (a P K : Nat) (pos : 0 < P) :
    ∃ m, 0 < m ∧ m ≤ (K+2*P-1)/P+1 ∧ ∃ j, K ≤ j ∧ j ≤ K+2*P-1 ∧
      cell a ((j:Int)-a) ≠ cell (a+m*P) ((j:Int)-a) := by
  by_contra! allsame
  let U := K+2*P-1
  let p : Int := (K:Int)-a+P-1
  have sample (m : Nat) (hm : m ≤ U/P+1) (x : Int)
      (xl : (K:Int)-a ≤ x) (xr : x ≤ (U:Int)-a) :
      cell (a+m*P) x = cell a x := by
    by_cases zero : m=0
    · simp [zero]
    have hpos : 0 < m := by omega
    let j := (x+a).toNat
    have hj : (j:Int)=x+a := Int.toNat_of_nonneg (by omega)
    have fixed := allsame m hpos hm j (by omega) (by change j ≤ U; omega)
    rw [show (j:Int)-a=x by omega] at fixed
    exact fixed.symm
  have ticks (s : Nat) (hs : s ≤ U) (x : Int) (hx : p ≤ x ∧ x ≤ p+1) :
      cell (a+s) x = cell (a+P+s) x := by
    let q := s/P
    let r := s%P
    have rem : r < P := Nat.mod_lt _ pos
    have quot : q ≤ U/P := Nat.div_le_div_right hs
    have split : r+q*P=s := Nat.mod_add_div' _ _
    have left : (a+q*P)+r=a+s := by omega
    have right : (a+(q+1)*P)+r=a+P+s := by rw [Nat.succ_mul]; omega
    rw [←left,←right]
    apply cone
    intro y hy hy'
    have lo : (K:Int)-a ≤ y := by dsimp [p] at hx; omega
    have hi : y ≤ (U:Int)-a := by dsimp [p] at hx; dsimp [U]; omega
    rw [sample q (by omega) y lo hi,sample (q+1) (by omega) y lo hi]
  apply window_jen_col (t₁:=a) (t₂:=a+P) (i:=p) U (by omega) (by dsimp [p,U]; omega)
    (fun s hs => ticks s hs p (by omega))
  intro s hs
  unfold orCol
  rw [ticks s (by omega) p (by omega),ticks s (by omega) (p+1) (by omega)]

/-- In particular the western discrepancy can be placed within 2P-1 sites of
the center, on one explicitly bounded admissible return. -/
theorem near_center (a P : Nat) (pos : 0 < P) (late : 2*P-1 ≤ a) :
    ∃ m, 0 < m ∧ m ≤ a/P+1 ∧ ∃ d, d ≤ 2*P-1 ∧
      cell a (-(d:Int)) ≠ cell (a+m*P) (-(d:Int)) := by
  obtain ⟨m,hm,hm',j,hj,hj',split⟩ := sampled a P (a-(2*P-1)) pos
  have hx : a-(2*P-1)+2*P-1=a := by omega
  rw [hx] at hm' hj'
  refine ⟨m,hm,hm',a-j,by omega,?_⟩
  rwa [show -((a-j:Nat):Int) = (j:Int)-a by omega]

end Rule30Submission.WesternWindow
