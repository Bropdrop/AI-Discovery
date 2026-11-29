import Ruliology.CellularAutomata.Rule30MaskedJen
import Ruliology.CellularAutomata.Rule30StripCertificates
import Mathlib.Data.Fintype.Pi

namespace Rule30Submission.Strip
open Ruliology.CellularAutomata Rule30Jen

/-- Positions in increasing order from -1 to e+1, including the center at 1. -/
abbrev Row (e : Nat) := Fin (e+3) → Bool

def mask (e : Nat) (x : Row e) := x ⟨1,by omega⟩ || x ⟨2,by omega⟩

def west {e : Nat} (x : Row e) (outer : Bool) (j : Fin (e+3)) : Bool :=
  if h : j.val=0 then outer else x ⟨j.val-1,by omega⟩

def east {e : Nat} (x : Row e) (outer : Bool) (j : Fin (e+3)) : Bool :=
  if h : j.val+1<e+3 then x ⟨j.val+1,h⟩ else outer

/-- A synchronous Rule 30 update at every site, with just two free inputs. -/
def next {e : Nat} (x : Row e) (l r : Bool) (j : Fin (e+3)) :=
  rule (west x l j) (x j) (east x r j)

def letter (e : Nat) (b : Bool) (x y : Row e) : Prop :=
  x ⟨1,by omega⟩=b ∧ ∃ l r, y=next x l r

instance (e : Nat) (b : Bool) (x y : Row e) : Decidable (letter e b x y) := by
  unfold letter; infer_instance

/-- Restriction of a physical row to the interval relative to p. -/
def restrict (e : Nat) (f : Int→Bool) (p : Int) : Row e :=
  fun j=>f (p+j.val-1)

/-- The physical rule supplies legal edges, including its update at p. -/
theorem physical (e : Nat) (u : Nat→Int→Bool)
    (law : ∀ t j,u (t+1) j=rule (u t (j-1)) (u t j) (u t (j+1)))
    (p : Int) (t : Nat) :
    letter e (u t p) (restrict e (u t) p) (restrict e (u (t+1)) p) := by
  refine ⟨by simp [restrict],u t (p-2),u t (p+(e:Nat)+2),?_⟩
  funext j
  have hj:=j.isLt
  have westEq : west (restrict e (u t) p) (u t (p-2)) j=u t ((p+(j.val:Nat)-1)-1) := by
    unfold west restrict
    split <;> rename_i val
    · rw [val]; simp; congr 1; omega
    · congr 1; dsimp; omega
  have eastEq : east (restrict e (u t) p) (u t (p+(e:Nat)+2)) j=u t ((p+(j.val:Nat)-1)+1) := by
    unfold east restrict
    split
    · congr 1; dsimp; omega
    · congr 1; omega
  exact (law _ _).trans (by simp only [next,westEq,eastEq,restrict])

theorem physical_mask (e : Nat) (f : Int→Bool) (p : Int) :
    mask e (restrict e f p)=(f p || f (p+1)) := by
  simp [mask,restrict,show p+2-1=p+1 by omega]

/-- Every path in a wider strip projects to a path of a narrower strip. -/
def trim {e f : Nat} (h : e≤f) (x : Row f) : Row e :=
  fun j=> x ⟨j.val,by omega⟩

theorem trim_mask {e f : Nat} (h : e≤f) (x : Row f) : mask e (trim h x)=mask f x := rfl

theorem trim_letter {e f : Nat} (h : e≤f) {b : Bool} {x y : Row f} (w : letter f b x y) :
    letter e b (trim h x) (trim h y) := by
  obtain ⟨clock,l,r,rfl⟩:=w
  refine ⟨clock,l,if has : e+3<f+3 then x ⟨e+3,has⟩ else r,?_⟩
  funext j
  have hj:=j.isLt
  let k:Fin (f+3):=⟨j.val,by omega⟩
  have W : west x l k=west (trim h x) l j := by simp only [west,trim,k]
  have E : east x r k=east (trim h x) (if has : e+3<f+3 then x ⟨e+3,has⟩ else r) j := by
    unfold east; simp only [k,trim]
    split <;> split <;> try rfl
    · rw [dite_eq_left (show e+3<f+3 by omega)]; congr 1; apply Fin.ext; dsimp; omega
    · omega
    · rw [dite_eq_right (show ¬e+3<f+3 by omega)]
  exact congrArg₂ (fun a c=>rule a (x k) c) W E

end Rule30Submission.Strip
