import Reservoir150
import ReservoirCount
import Mathlib.Data.Nat.Log

namespace Rule30Submission.ReservoirLinear150
open Rule30Submission.SourceMemory Rule30Submission.Blocks Rule30Submission.ReservoirCount

private theorem join (f : Field) (a b : Nat) : run f (a+b) = run (run f a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L ih

private theorem jump (r : Nat) (f : Field) : run f (2^r) = skip (2^r) f := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ,Nat.mul_two,join,ih,ih]
    funext x
    simp only [skip,three,show x-((2^r:Nat):Int)-(2^r:Nat)=x-((2^r+2^r:Nat):Int) by omega,
      show x+((2^r:Nat):Int)+(2^r:Nat)=x+((2^r+2^r:Nat):Int) by omega,
      sub_add_cancel,add_sub_cancel_right,Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
    simp [Bool.xor_left_comm]

/-- At times divisible by 2^r the singleton linear field vanishes at all
spatial sites outside the grid of spacing 2^r. -/
private theorem grid (r m : Nat) (x : Int) (away : ¬ ((2^r:Nat):Int) ∣ x) :
    run (point 0) (m*2^r) x=false := by
  induction m generalizing x with
  | zero =>
    have h : x ≠ 0 := by intro e; exact away (e ▸ dvd_zero _)
    simp [run,point,h]
  | succ m ih =>
    rw [Nat.succ_mul,join,jump]
    change three _ _ _=false
    have l : ¬((2^r:Nat):Int) ∣ x-(2^r:Nat) := by
      intro e
      have := dvd_add e (dvd_refl ((2^r:Nat):Int))
      exact away (by simpa using this)
    have h : ¬((2^r:Nat):Int) ∣ x+(2^r:Nat) := by
      intro e
      have := dvd_sub e (dvd_refl ((2^r:Nat):Int))
      exact away (by simpa using this)
    change three (run (point 0) (m*2^r) (x-(2^r:Nat))) (run (point 0) (m*2^r) x)
      (run (point 0) (m*2^r) (x+(2^r:Nat))) = false
    rw [ih _ l,ih _ away,ih _ h]
    rfl

private theorem local_run (f g : Field) (s : Nat) (x : Int)
    (agree : ∀ y, x-s ≤ y → y ≤ x+s → f y=g y) : run f s x=run g s x := by
  induction s generalizing x with
  | zero => exact agree x (by omega) (by omega)
  | succ s ih =>
    change three (run f s (x-1)) (run f s x) (run f s (x+1)) =
      three (run g s (x-1)) (run g s x) (run g s (x+1))
    rw [ih (x-1) (fun y l h=>agree y (by omega) (by omega)),
        ih x (fun y l h=>agree y (by omega) (by omega)),
        ih (x+1) (fun y l h=>agree y (by omega) (by omega))]

def rows (t i : Nat) := run (point 0) t ((i+1:Nat):Int)

private def decode (k D : Nat) (sb : Fin D × Bool) : Word k :=
  fun i => run (fun x => if x=0 then true else if x=(D:Int) then sb.2 else false)
    sb.1.val ((i.val+1:Nat):Int)

/-- All eastern words, at all times, lie in a common explicit collection
of at most twice the least dyadic cover size. Only one unknown coarse-grid
cell, at +D, can enter the cone; the cell at zero is permanently black. -/
theorem cover (k r : Nat) (within : k ≤ 2^r) :
    ∃ W : Finset (Word k), W.card ≤ 2*(2^r) ∧ ∀ t, «prefix» rows k t ∈ W := by
  classical
  let D := 2^r
  have pos : 0<D := Nat.two_pow_pos _
  refine ⟨Finset.univ.image (decode k D), ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp [D,Nat.mul_comm]
  intro t
  let m := t/D
  let s := t%D
  have short : s<D := Nat.mod_lt _ pos
  have time : t=m*D+s := by simpa only [m,s,Nat.mul_comm m D] using (Nat.div_add_mod t D).symm
  let b := run (point 0) (m*D) (D:Int)
  apply Finset.mem_image.mpr
  refine ⟨(⟨s,short⟩,b),Finset.mem_univ _,?_⟩
  funext i
  change run _ s ((i.val+1:Nat):Int) = run (point 0) t ((i.val+1:Nat):Int)
  rw [time,join]
  apply local_run
  intro y lo hi
  have e : 0<(D:Int) := by omega
  have low : -(D:Int)<y := by omega
  have high : y<2*(D:Int) := by change k≤D at within; omega
  by_cases z : y=0
  · subst y
    change true = _
    exact (Reservoir150.control.1 _).symm
  by_cases atD : y=(D:Int)
  · subst y
    simp [Nat.ne_of_gt pos,b]
  have away : ¬(D:Int) ∣ y := by
    rintro ⟨a,ha⟩
    rcases (by omega : a≤ -1 ∨ a=0 ∨ a=1 ∨ 2≤a) with small|zero|one|large
    · have := mul_le_mul_of_nonneg_left small (le_of_lt e)
      simp only [mul_neg,mul_one] at this
      omega
    · subst a; simp_all
    · subst a; simp_all
    · have := mul_le_mul_of_nonneg_left large (le_of_lt e)
      rw [mul_comm (D:Int) 2] at this
      omega
  simp only [ite_eq_right z,ite_eq_right atD]
  exact (grid r m y away).symm

/-- Sampling any prescribed sequence of times, and retaining only cofinally
recurring words, cannot exceed this all-time linear bound. -/
theorem recurrent_bound (k : Nat) (positive : 0<k) (ages : Nat→Nat) :
    (reservoir (fun t => rows (ages t)) k).card < 4*k := by
  classical
  let r := Nat.clog 2 k
  have within : k≤2^r := Nat.le_pow_clog (by decide) _
  obtain ⟨W,cap,all_⟩ := cover k r within
  have sub : reservoir (fun t => rows (ages t)) k ⊆ W := by
    intro w hw
    have recurs_ : recurs (fun t => rows (ages t)) k w := by simpa [reservoir] using hw
    obtain ⟨t,_,eq⟩ := recurs_ 0
    exact eq ▸ all_ (ages t)
  have count := (Finset.card_le_card sub).trans cap
  obtain rfl|large := (by omega : k=1 ∨ 1<k)
  · simpa [r] using Nat.lt_of_le_of_lt count (by decide)
  have below : 2^r<2*k := by
    have a := Nat.pow_pred_clog_lt_self (b:=2) (by decide) large
    have rz : 0<r := Nat.clog_pos (by decide) large
    change 2^r.pred<k at a
    rw [← Nat.succ_pred_eq_of_pos rz, pow_succ]
    omega
  omega

end Rule30Submission.ReservoirLinear150
