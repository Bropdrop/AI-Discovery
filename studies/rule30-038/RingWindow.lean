import R037
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.RingWindow
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- Three choices per tick suffice to encode two neighboring columns ending
white. When the eastern cell is black, its next value determines the west bit. -/
def width (k : Nat) := 3^k
private def code (a b : Bool) : Fin 3 := if b then 2 else if a then 1 else 0
private def sig (u : Nat→Nat→Bool) (k j : Nat) (t : Fin k) :=
  code (u t.val j) (u t.val (j+1))

/-- Within the vacuum collar two time-column pairs repeat. The known final
vacuum and the actual rule pull the match all the way to the original
observation site, keeping every clock phase intact. -/
theorem seam (u : Nat→Nat→Bool) (k : Nat)
    (law : ∀ t<k,∀ j,u (t+1) (j+1)=rule (u t j) (u t (j+1)) (u t (j+2)))
    (zero : ∀ j,j≤width k+1 → u k j=false) :
    ∃ p : Nat,0<p ∧ p≤width k ∧ ∀ t≤k,∀ j≤1,u t (j+p)=u t j := by
  classical
  let f (i : Fin (width k+1)):=sig u k i.val
  have ne : ¬Function.Injective f := by
    intro inject
    have h:=Fintype.card_le_of_injective f inject
    simp only [Fintype.card_fun,Fintype.card_fin] at h
    exact Nat.not_succ_le_self (width k) h
  obtain ⟨i,j,same,apart⟩:=Function.not_injective_iff.mp ne
  have pair : ∃ l r : Nat,l<r ∧ r≤width k ∧ sig u k l=sig u k r := by
    have ij : i.val≠j.val := fun h=>apart (Fin.ext h)
    have a:=i.isLt
    have b:=j.isLt
    rcases lt_or_gt_of_ne ij with lt|gt
    · exact ⟨_,_,lt,by omega,same⟩
    · exact ⟨_,_,gt,by omega,same.symm⟩
  obtain ⟨l,r,order,cap,match_⟩:=pair
  let p:=r-l
  have read (n : Nat) (hn : n≤k) :
      u (k-n) l=u (k-n) r ∧ u (k-n) (l+1)=u (k-n) (r+1) := by
    induction n with
    | zero =>
      simp only [Nat.sub_zero]
      rw [zero l (by omega),zero r (by omega),zero (l+1) (by omega),zero (r+1) (by omega)]
      exact ⟨rfl,rfl⟩
    | succ n ih =>
      let t := k-(n+1)
      have next : t+1=k-n := by dsimp [t];omega
      have before : t<k := by dsimp [t];omega
      have east := (ih (by omega)).2
      rw [←next,law t before l,law t before r] at east
      have symbol := congrFun match_ (⟨t,before⟩ : Fin k)
      have decode : ∀a b c d e f : Bool,code a b=code d e →
          rule a b c=rule d e f → a=d ∧ b=e := by decide
      exact decode _ _ _ _ _ _ symbol east
  have both (t : Nat) (ht : t≤k) : u t (l+p)=u t l ∧ u t (l+1+p)=u t (l+1) := by
    have eq:=read (k-t) (by omega)
    rw [show k-(k-t)=t by omega] at eq
    rw [show l+p=r by dsimp [p];omega,show l+1+p=r+1 by dsimp [p];omega]
    exact ⟨eq.1.symm,eq.2.symm⟩
  have down (d : Nat) (hd : d≤l) : ∀t≤k,
      u t ((l-d)+p)=u t (l-d) ∧ u t ((l-d)+1+p)=u t ((l-d)+1) := by
    induction d with
    | zero => simpa using both
    | succ d ih =>
      intro t ht
      let j:=l-(d+1)
      have aj : j+1=l-d := by dsimp [j];omega
      have prev:=ih (by omega) t ht
      refine ⟨?_,by simpa only [←aj] using prev.1⟩
      change u t (j+p)=u t j
      by_cases end_ : t=k
      · subst t
        rw [zero _ (by dsimp [p,j];omega),zero _ (by dsimp [j];omega)]
      · have upper:= (ih (by omega) (t+1) (by omega)).1
        have aim : u (t+1) (j+p+1)=u (t+1) (j+1) := by
          simpa only [←aj,show j+1+p=j+p+1 by omega] using upper
        rw [law t (by omega),law t (by omega)] at aim
        have middle : u t (j+p+1)=u t (j+1) := by
          simpa only [←aj,show j+1+p=j+p+1 by omega] using prev.1
        have east : u t (j+p+2)=u t (j+2) := by
          simpa only [←aj,show j+1+1+p=j+p+2 by omega,show j+1+1=j+2 by omega] using prev.2
        rw [middle,east] at aim
        exact Bool.xor_left_inj.mp aim
  refine ⟨p,by dsimp [p];omega,by dsimp [p];omega,fun t ht j hj=>?_⟩
  have got:=down l (le_refl _) t ht
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simpa using got.1
  · simpa using got.2

end Rule30Submission.RingWindow
