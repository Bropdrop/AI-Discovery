import Ruliology.CellularAutomata.Rule30Realization
import Mathlib.Tactic

namespace Rule30Submission.FusionControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

/-- Two translates of the one-black-in-three spatial word, with white at zero. -/
def tail (b : Bool) (p : Int) := decide (p%3=if b then 2 else 1)

private theorem parent (b : Bool) (p : Int) :
    rule (tail b (p-1)) (tail b p) (tail b (p+1))=true := by
  have h : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
  rcases h with h|h|h <;> cases b <;> simp [tail,rule,Int.sub_emod,Int.add_emod,h]

private theorem right_fuses (c : Nat→Bool) (t : Nat) (p : Int) (hp : 1≤p) :
    rh (tail false) c (t+1) p=rh (tail true) c (t+1) p := by
  induction t generalizing p with
  | zero =>
    by_cases first : p=1
    · subst p
      change rule (c 0) true false=rule (c 0) false true
      rfl
    · change rule (if p=1 then c 0 else tail false (p-1)) _ _ =
        rule (if p=1 then c 0 else tail true (p-1)) _ _
      rw [ite_eq_right first,ite_eq_right first]
      exact (parent false p).trans (parent true p).symm
  | succ t ih =>
    change rule (if p=1 then c (t+1) else rh (tail false) c (t+1) (p-1))
      (rh (tail false) c (t+1) p) (rh (tail false) c (t+1) (p+1)) =
      rule (if p=1 then c (t+1) else rh (tail true) c (t+1) (p-1))
      (rh (tail true) c (t+1) p) (rh (tail true) c (t+1) (p+1))
    by_cases first : p=1
    · rw [ite_eq_left first,ite_eq_left first,ih _ hp,ih _ (by omega)]
    · rw [ite_eq_right first,ite_eq_right first,ih _ (by omega),ih _ hp,ih _ (by omega)]

private theorem west_same (c : Nat→Bool) (black : c 0=true) (d t : Nat) :
    lc (tail false) c d t=lc (tail true) c d t := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one =>
    change xor _ (c t || rh (tail false) c t 1)=xor _ (c t || rh (tail true) c t 1)
    cases t with
    | zero => rw [black];rfl
    | succ t => rw [right_fuses c t 1 (by decide)]
  | more d ih jh => simp only [lc,ih,jh]

/-- Even for a prescribed nonconstant periodic clock, an eastern disagreement
at the immediate neighbor can disappear completely after one step. The
initial west is identical. Such a coalescence uses infinitely many differing
initial eastern bits. -/
theorem arbitrary_clock (c : Nat→Bool) (black : c 0=true) :
    ∃ x y : Int→Bool,
    (∀ t,evol x t 0=c t ∧ evol y t 0=c t) ∧
    (∀ p,p≤0 → x p=y p) ∧ x 1≠y 1 ∧
    (∀ N : Nat,∃ p : Nat,N<p ∧ x p≠y p) ∧
    (∀ t : Nat,evol x (t+1)=evol y (t+1)) ∧
    (∀ t,(evol x t 0 || evol x t 1)=(evol y t 0 || evol y t 1)) := by
  let x:=conf (tail false) c
  let y:=conf (tail true) c
  have xspec:=realize (tail false) c
  have yspec:=realize (tail true) c
  have co (t : Nat) : evol x (t+1)=evol y (t+1) := by
    funext p
    unfold x y
    rw [evol_conf,evol_conf]
    by_cases hp : 1≤p
    · rw [ite_eq_left hp,ite_eq_left hp];exact right_fuses _ _ _ hp
    · rw [ite_eq_right hp,ite_eq_right hp];exact west_same _ black _ _
  refine ⟨x,y,fun t=>⟨xspec.2 t,yspec.2 t⟩,?_,?_,?_,co,?_⟩
  · intro p hp
    change (if 1≤p then _ else _)= (if 1≤p then _ else _)
    rw [ite_eq_right (by omega : ¬1≤p),ite_eq_right (by omega : ¬1≤p)]
    exact west_same _ black _ _
  · exact (by decide : tail false 1≠tail true 1)
  · intro N
    let p:=3*N+1
    refine ⟨p,by dsimp [p];omega,?_⟩
    change conf (tail false) c p≠conf (tail true) c p
    rw [xspec.1 _ (by dsimp [p];omega),yspec.1 _ (by dsimp [p];omega)]
    have residue : (p:Int)%3=1 := by dsimp [p];omega
    simp [tail,residue]
  · intro t
    cases t with
    | zero => rw [show evol x 0 0=true from (xspec.2 0).trans black,
        show evol y 0 0=true from (yspec.2 0).trans black];rfl
    | succ t => rw [co]

/-- Right-permutivity in the linear control prevents one-step fusion of
such a common western ray when its first eastern bit differs. -/
theorem rule150_contrast (x y : Int→Bool)
    (west : ∀ p,p≤0 → x p=y p) (east : x 1≠y 1) :
    xor (xor (x (-1)) (x 0)) (x 1) ≠ xor (xor (y (-1)) (y 0)) (y 1) := by
  rw [west (-1) (by decide),west 0 le_rfl]
  exact fun h=>east (Bool.xor_right_inj.mp h)

end Rule30Submission.FusionControl
