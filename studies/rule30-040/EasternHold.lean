import EasternRay
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
import Ruliology.CellularAutomata.Rule30DrivenPrefix

namespace Rule30Submission.EasternHold
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30DrivenPrefix
open Rule30Submission.EasternFront Rule30Submission.EasternRay

/-- Repeatedly paying the one-tick charge is impossible. If the mask is
silent over the first nine ages, the first eastern discrepancy cannot stay
at the same site throughout all ten observations. -/
theorem no_nine (x y : Int→Bool) (p : Int) (a d : Nat)
    (silent : ∀s<9,mask (half x p) (a+s)=mask (half y p) (a+s)) :
    ¬∀s≤9,First (half x p) (half y p) (a+s) d := by
  intro all_
  have pos:0<d:=(all_ 0 (by decide)).1
  have gates (s : Nat) (small : s<9) :
      half x p (a+s) (d-1)=true ∧ half y p (a+s) (d-1)=true := by
    have first:=all_ s (by omega)
    have same:=first.2.1 (d-1) (by omega)
    have black : half x p (a+s) (d-1)=true := by
      cases on:half x p (a+s) (d-1) with
      | true => rfl
      | false =>
        by_cases edge : d=1
        · subst d
          have eq:=silent s small
          unfold mask at eq
          change half x p (a+s) 0=false at on
          have c : half y p (a+s) 0=false := same.symm.trans on
          rw [on,c] at eq
          exact False.elim (first.2.2 (by simpa using eq))
        · have next := all_ (s+1) (by omega)
          have classification := classify (physical_step x p) (physical_step y p) first next
          have shrink:=classification.1 (by omega) on
          omega
    exact ⟨black,same.symm.trans black⟩
  let site:=p+((d-1:Nat):Int)
  have gx:=Rule30FiniteBlackRuns.black_shield x site 1 a (fun s hs=>(gates s hs).1) 1 (by decide) (by decide)
  have gy:=Rule30FiniteBlackRuns.black_shield y site 1 a (fun s hs=>(gates s hs).2) 1 (by decide) (by decide)
  have final_:evol x (a+9) (p+d)=evol y (a+9) (p+d) := by
    convert gx.1.trans gy.1.symm using 2 <;> dsimp [site] <;> omega
  exact (all_ 9 le_rfl).2.2 final_

private def row (b : Nat) (p : Int) := if p< -15 then false else b.testBit (p+15).toNat

private theorem simulation (b t j : Nat) (cone : t≤j) :
    (packed (fun _=>false) b t).testBit j=evol (row b) t ((j:Int)-15) := by
  induction t generalizing j with
  | zero =>
    simp only [packed,evol,row,ite_eq_right (by omega : ¬(j:Int)-15 < -15),
      sub_add_cancel,Int.toNat_natCast]
  | succ t ih =>
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
    rw [packed,step_bit,evol]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,ih k (by omega),
      ih (k+1) (by omega),ih (k+1+1) (by omega),rule]
    rw [show (k.succ:Int)-15-1=(k:Int)-15 by omega,
      show (k.succ:Int)-15+1=((k+1+1:Nat):Int)-15 by omega]

/-- Two genuine finite full-line seeds realize eight successive one-tick
holds. Black center clocks conceal the discrepancy at site one through
absolute age eight. Both site-one readings then become white at age nine. -/
theorem eight_holds :
    ∃x y:Int→Bool,(∀j,j< -15 ∨ 5<j → x j=false ∧ y j=false) ∧
      (∀s≤9, evol x s 0=true ∧ evol y s 0=true) ∧
      (∀s≤8,First (half x 0) (half y 0) s 1 ∧ charge (half x 0) (half y 0) s 1 =
        (if s<8 then 1 else 2)) ∧ evol x 9 1=false ∧ evol y 9 1=false := by
  let A:=0x1caa80
  let B:=0x13aa80
  have finite (j : Int) (h : j< -15 ∨ 5<j) : row A j=false ∧ row B j=false := by
    cases h with
    | inl h => simp [row,h]
    | inr h =>
      unfold row
      rw [ite_eq_right (by omega : ¬ j< -15),ite_eq_right (by omega : ¬ j< -15)]
      constructor <;> apply Nat.testBit_lt_two_pow <;>
        exact lt_of_lt_of_le (b:=2^21) (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have colors : ∀ s : Fin 10, (packed (fun _=>false) A s.val).testBit 15=true ∧ (packed (fun _=>false) B s.val).testBit 15=true := by decide +kernel
  have pair : ∀ s : Fin 9, (packed (fun _=>false) A s.val).testBit 16≠(packed (fun _=>false) B s.val).testBit 16 ∧
      (if (packed (fun _=>false) A s.val).testBit 16 then (packed (fun _=>false) B s.val).testBit 17
      else (packed (fun _=>false) A s.val).testBit 17)=decide (s.val=8) := by decide +kernel
  have get (b s j : Nat) (hs : s≤9) : (packed (fun _=>false) b s).testBit (15+j)=evol (row b) s (j:Int) := by
    convert simulation b s (15+j) (by omega) using 2;omega
  have center (s : Nat) (hs : s≤9) : evol (row A) s 0=true ∧ evol (row B) s 0=true := by
    obtain ⟨l,r⟩:=colors ⟨s,by omega⟩
    exact ⟨(get A s 0 hs).symm.trans l,(get B s 0 hs).symm.trans r⟩
  refine ⟨row A,row B,finite,center,?_,(get A 9 1 (by decide)).symm.trans (by decide +kernel),
    (get B 9 1 (by decide)).symm.trans (by decide +kernel)⟩
  intro s hs
  obtain ⟨l,r⟩:=center s (by omega)
  obtain ⟨diff,side⟩:=pair ⟨s,by omega⟩
  have a1 : evol (row A) s 1=(packed (fun _=>false) A s).testBit 16 := (get A s 1 (by omega)).symm
  have b1 : evol (row B) s 1=(packed (fun _=>false) B s).testBit 16 := (get B s 1 (by omega)).symm
  have a2 : evol (row A) s 2=(packed (fun _=>false) A s).testBit 17 := (get A s 2 (by omega)).symm
  have b2 : evol (row B) s 2=(packed (fun _=>false) B s).testBit 17 := (get B s 2 (by omega)).symm
  have ray : half (row A) 0 s 1≠half (row B) 0 s 1 := by
    change evol (row A) s 1≠evol (row B) s 1
    rw [a1,b1];exact diff
  refine ⟨⟨by decide,fun j h=>by simpa [half,show j=0 by omega] using l.trans r.symm,ray⟩,?_⟩
  change (if evol (row A) s 0 then (if (if evol (row A) s 1 then evol (row B) s 2 else evol (row A) s 2) then 2 else 1) else 0)=_
  rw [l,a1,b2,a2]
  change (if (if (packed _ A s).testBit 16 then (packed _ B s).testBit 17 else (packed _ A s).testBit 17) then 2 else 1) = _
  change (if _ then (packed _ B s).testBit 17 else (packed _ A s).testBit 17)=decide (s=8) at side
  rw [side]
  by_cases small : s<8
  · simp [small,show s≠8 by omega]
  · simp [show s=8 by omega]

end Rule30Submission.EasternHold
