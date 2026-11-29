import TileRepeat

namespace Rule30Submission.TileLocal
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.MovingEval Rule30Submission.Sieve
open Rule30Submission.TileTransfer Rule30Submission.TileRepeat

/-- The three genuine bonds that enter the two lanes of a level-one tile.
    σ is the physical displacement when the depth index increases by one. -/
def signature (t : Nat) (x σ : Int) : Bool × Bool :=
  (xor (xor (Q t x) (Q (t+1) x)) (Q t (x+σ)), Q t (x+σ))

def field (A : Nat) (c σ : Int) (i : Site) : State :=
  (bit (Q (A+i.2) (c+σ*(i.1:Int))),0)

private theorem bit_xor (a b : Bool) : bit (xor a b)=bit a+bit b := by
  cases a <;> cases b <;> decide

theorem level_one (A : Nat) (c σ : Int) (n s : Nat) :
    tile (field A c σ) 1 (n,s) =
      let v := signature (A+2*s) (c+σ*↑(2*n)) σ
      (bit v.1,bit v.2) := by
  simp only [tile,field,child,adj,signature,bit_xor,Prod.mk_add_mk,add_zero,zero_add,
      add_assoc,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

theorem east_iff (t : Nat) (x : Int) :
    signature t x (-1)=(true,true) ↔ eastPattern t x := by
  simp only [signature,Q,cell,eastPattern,show x+(-1)=x-1 by omega,
    show x-1+1=x by omega,show x+1-1=x by omega,show x+1+1=x+2 by omega]
  exact (by decide : ∀ a b c d : Bool,
    (xor (xor (b && c) ((rule a b c) && (rule b c d))) (a && b),a && b)=(true,true) ↔
      a=true ∧ b=true ∧ c=false) _ _ _ _

theorem west_iff (t : Nat) (x : Int) :
    signature t x 1=(true,true) ↔ westPattern t x := by
  simp only [signature,Q,cell,westPattern,show x+1-1=x by omega,show x+1+1=x+2 by omega]
  exact (by decide : ∀ a b c d : Bool,
    (xor (xor (b && c) ((rule a b c) && (rule b c d))) (c && d),c && d)=(true,true) ↔
      a=true ∧ b=false ∧ c=true ∧ d=true) _ _ _ _

theorem east_adjacent (t : Nat) (x : Int) :
    ¬(signature t x (-1)=(true,true) ∧ signature t (x+2) (-1)=(true,true)) := by
  rw [east_iff,east_iff]
  rintro ⟨⟨_,_,a⟩,b,_⟩
  rw [show x+2-1=x+1 by omega,a] at b
  contradiction

theorem west_adjacent (t : Nat) (x : Int) :
    ¬(signature t x 1=(true,true) ∧ signature t (x+2) 1=(true,true)) := by
  rw [west_iff,west_iff]
  rintro ⟨⟨_,_,_,a⟩,_,b,_⟩
  rw [a] at b
  contradiction

theorem east_two (t : Nat) (x : Int) (full : signature t x (-1)=(true,true)) :
    cell (t+2) (x+1)=true := by
  obtain ⟨a,b,c⟩ := (east_iff t x).mp full
  simp only [cell,show x+1-1=x by omega,show x+1+1=x+2 by omega,
    show x+2-1=x+1 by omega,a,b,c]
  exact (by decide : ∀ d e : Bool,
    rule (rule true true false) (rule true false d) (rule false d e)=true) _ _

theorem east_no_return (t : Nat) (x : Int) :
    ¬(signature t x (-1)=(true,true) ∧ signature (t+2) x (-1)=(true,true)) := by
  rintro ⟨h,k⟩
  have z := ((east_iff _ _).mp k).2.2
  rw [east_two t x h] at z
  contradiction

end Rule30Submission.TileLocal
