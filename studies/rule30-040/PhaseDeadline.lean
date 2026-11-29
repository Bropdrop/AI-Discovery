import GateBarrier
import Ruliology.CellularAutomata.Rule30MaskedJen

namespace Rule30Submission.PhaseDeadline
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission.EasternRay Rule30Submission.GateBarrier

private theorem launch (a : Nat) : ∀t p,evol (cell a) t p=cell (a+t) p := by
  intro t
  induction t with
  | zero => simp [evol]
  | succ t ih => intro p; rw [show a+(t+1)=a+t+1 by omega,evol,cell,ih,ih,ih]

/-- Consecutive phase-aligned launches suffice to force a western arrival of
depth at most one plus the last white phase. The start phase is arbitrary.
The same launches must pass every ordered one-background barrier test.
Only the indicated finite interval of center agreement is needed. -/
theorem aligned (a P K : Nat) (positive : 0<P)
    (clock : ∀s≤a+P,cell (a+s) 0=cell (a+P+s) 0)
    (blackTail : ∀s<a+P,K≤s%P → cell (a+s) 0=true) :
    ∃ q h : Nat, let A:=a+q*P
      q*P+h<a+P ∧ h<P ∧ h<K ∧
      Timing.westAt (cell A) (cell (A+P)) 0 0 (h+1) ∧
      cell (A+h) 0=false ∧
      ∀ k, (∀j≤k,cell A (j:Nat)=cell (A+P) j) →
        depth (half (cell A) 0) k h=0 := by
  classical
  have someFork : ∃s<a+P,Rule30MaskedJen.orCol 0 (a+s)≠Rule30MaskedJen.orCol 0 (a+P+s) := by
    by_contra! eq
    exact Rule30MaskedJen.window_jen (t₁:=a) (t₂:=a+P) (by omega) clock eq
  obtain ⟨s,hs,ds⟩:=someFork
  let q:=s/P
  let r:=s%P
  let A:=a+q*P
  have split_ : r+q*P=s := Nat.mod_add_div' _ _
  have bounded : r<P := Nat.mod_lt _ positive
  have align₁ : A+r=a+s := by dsimp [A];omega
  have align₂ : A+P+r=a+P+s := by dsimp [A];omega
  have someAligned : ∃h,Rule30MaskedJen.orCol 0 (A+h)≠Rule30MaskedJen.orCol 0 (A+P+h) := by
    exact ⟨r,by simpa only [align₁,align₂] using ds⟩
  let h:=Nat.find someAligned
  have cap : h≤r := Nat.find_min' someAligned (by simpa only [align₁,align₂] using ds)
  have observed := Nat.find_spec someAligned
  change Rule30MaskedJen.orCol 0 (A+h)≠Rule30MaskedJen.orCol 0 (A+P+h) at observed
  have eqc (t : Nat) (ht : t≤h+1) : evol (cell A) t 0=evol (cell (A+P)) t 0 := by
    have E:=clock (q*P+t) (by omega)
    simpa only [launch, A, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using E
  have fork : Timing.maskAt (cell A) (cell (A+P)) 0 h := by
    refine ⟨fun i hi=>?_,?_⟩
    · have before_ := not_not.mp (Nat.find_min someAligned hi)
      simpa [Rule30FiniteMaskedJen.orCol,Rule30MaskedJen.orCol,launch] using before_
    · simpa [Rule30FiniteMaskedJen.orCol,Rule30MaskedJen.orCol,launch] using observed
  have west := (Timing.first_iff _ _ _ _ eqc).mp fork
  have white (t : Nat) (co : cell (A+t) 0=cell (A+P+t) 0)
      (diff : Rule30MaskedJen.orCol 0 (A+t)≠Rule30MaskedJen.orCol 0 (A+P+t)) :
      cell (A+t) 0=false := by
    cases e : cell (A+t) 0
    · rfl
    · exact False.elim (diff (by simp [Rule30MaskedJen.orCol,←co,e]))
  have rwht:=white r (by rw [align₁,align₂];exact clock s (by omega))
    (by simpa only [align₁,align₂] using ds)
  have kBound : r<K := by
    by_contra! no
    rw [align₁,blackTail s hs no] at rwht
    contradiction
  refine ⟨q,h,?_⟩
  dsimp only
  refine ⟨by omega,by omega,by omega,west,?_,?_⟩
  · exact white h (by simpa only [launch] using eqc h (by omega)) observed
  · intro k init
    change depth (half (cell A) 0) k h=0
    by_contra! notZero
    have fail:=missed_deadline (cell A) (cell (A+P)) 0 h k west (by simpa using init) (by omega)
    exact fail.2 (eqc _ le_rfl)

end Rule30Submission.PhaseDeadline
