import EasternRay
import TimingCertificate
import Ruliology.CellularAutomata.Rule30Window

namespace Rule30Submission.EasternCross
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen
open Rule30Submission.EasternFront Rule30Submission.EasternRay Rule30Submission.Timing

/-- If the first radial discrepancies match, the preceding center agreement
already follows from the two launch rows. At the meeting age the sole remaining
test is whether every gate on the fastest eastern diagonal was white. -/
theorem balanced_row (x y : Int→Bool) (p : Int) (h : Nat)
    (west : westAt x y p 0 (h+1)) (east : First (half x p) (half y p) 0 (h+1)) :
    (∀s≤h,evol x s p=evol y s p) ∧
    (evol x (h+1) p=evol y (h+1) p ↔ ∀s≤h,evol x s (p+(h-s:Nat))=false) := by
  let z:=p-((h+1:Nat):Int)
  have band (j : Int) (left : z<j) (right : j≤p+h) : x j=y j := by
    by_cases low : j≤p
    · have bit:=west.1 (p-j).toNat (by dsimp [z] at left;omega)
      simpa only [evol,show p-(((p-j).toNat:Nat):Int)=j by omega] using bit
    · have bit:=east.2.1 (j-p).toNat (by omega)
      simpa only [half,evol,show p+(((j-p).toNat:Nat):Int)=j by omega] using bit
  have earlier (s : Nat) (hs : s≤h) : evol x s p=evol y s p := by
    have clean:= TimingCertificate.sweep x y z (p+h) west.2 band s (by dsimp [z];omega)
    exact clean.2 p (by dsimp [z];omega) (by omega)
  exact ⟨earlier,balanced x y p h west east earlier⟩

private theorem firstTick (x : Int→Bool) (n : Nat) (j : Int) :
    evol (evol x 1) n j=evol x (n+1) j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    change rule (evol (evol x 1) n (j-1)) (evol (evol x 1) n j) (evol (evol x 1) n (j+1))=_
    rw [ih,ih,ih]
    rfl

/-- A row-only exact test with a one-cell eastern head start. The two black
gates erase the initially nearer eastern fork. All center ages before R+1
match and the first differing center age is exactly R+1. -/
theorem double_cut_arrival (x y : Int→Bool) (p : Int) (R : Nat)
    (west : westAt x y p 0 (R+1))
    (east : First (half x p) (half y p) 0 R)
    (dark : x (p+(R-1:Nat))=true)
    (outerDark : outer (half x p) (half y p) 0 R=true) :
    (∀s<R+1,evol x s p=evol y s p) ∧ evol x (R+1) p≠evol y (R+1) p := by
  have pos:=east.1
  have same : x p=y p := by simpa [evol] using west.1 0 (by omega)
  have left : x (p-1)=y (p-1) := by simpa [evol] using west.1 1 (by omega)
  have clock : evol x 1 p=evol y 1 p := by
    change rule (x (p-1)) (x p) (x (p+1))=rule (y (p-1)) (y p) (y (p+1))
    rw [←left,←same]
    by_cases near:R=1
    · have on:x p=true:=by simpa [near] using dark
      rw [on]; simp [rule]
    · rw [show x (p+1)=y (p+1) by simpa [half,evol] using east.2.1 1 (by omega)]
  have clear:=double_cut (physical_step x p) (physical_step y p) 0 R east (by simpa [half] using clock) dark outerDark
  have atOne : westAt x y p 1 R := by
    constructor
    · intro j cap
      cases j with
      | zero => simpa using clock
      | succ j =>
        change rule (x (p-((j+1:Nat):Int)-1)) (x (p-(j+1:Nat))) (x (p-((j+1:Nat):Int)+1))=_
        rw [show p-((j+1:Nat):Int)-1=p-(j+2:Nat) by omega,
            show p-((j+1:Nat):Int)+1=p-(j:Nat) by omega]
        change _=rule (y (p-((j+1:Nat):Int)-1)) (y (p-(j+1:Nat))) (y (p-((j+1:Nat):Int)+1))
        rw [show p-((j+1:Nat):Int)-1=p-(j+2:Nat) by omega,show p-((j+1:Nat):Int)+1=p-(j:Nat) by omega]
        have A:x (p-(j+2:Nat))=y (p-(j+2:Nat)):=west.1 _ (by omega)
        have B:x (p-(j+1:Nat))=y (p-(j+1:Nat)):=west.1 _ (by omega)
        have C:x (p-(j:Nat))=y (p-(j:Nat)):=west.1 _ (by omega)
        rw [A,B,C]
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
      change rule (x (p-((k+1:Nat):Int)-1)) (x (p-(k+1:Nat))) (x (p-((k+1:Nat):Int)+1)) ≠
        rule (y (p-((k+1:Nat):Int)-1)) (y (p-(k+1:Nat))) (y (p-((k+1:Nat):Int)+1))
      rw [show p-((k+1:Nat):Int)-1=p-(k+2:Nat) by omega,show p-((k+1:Nat):Int)+1=p-(k:Nat) by omega]
      have eq1 : x (p-(k+1:Nat))=y (p-(k+1:Nat)):=west.1 _ (by omega)
      have eq2 : x (p-(k:Nat))=y (p-(k:Nat)):=west.1 _ (by omega)
      rw [eq1,eq2]
      exact fun eq=>west.2 (Bool.xor_left_inj.mp eq)
  have result:=TimingCertificate.arrival (evol x 1) (evol y 1) p R pos atOne
    (fun j _ cap=>clear j cap)
  refine ⟨?_,?_⟩
  · intro s small
    cases s with
    | zero => exact same
    | succ s => simpa only [firstTick] using result.1 s (by omega)
  · simpa only [firstTick] using result.2

end Rule30Submission.EasternCross
