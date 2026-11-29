import BranchAncestry

namespace Rule30Submission.Timing
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30FiniteMaskedJen

/-- At age t, read from p westward until the first discrepancy, at depth d. -/
def westAt (x y : Int→Bool) (p : Int) (t d : Nat) : Prop :=
  (∀j : Nat,j<d → evol x t (p-j)=evol y t (p-j)) ∧ evol x t (p-d)≠evol y t (p-d)

def maskAt (x y : Int→Bool) (p : Int) (h : Nat) : Prop :=
  (∀s<h,orCol x p s=orCol y p s) ∧ orCol x p h≠orCol y p h

/-- One common next center moves the nearest western discrepancy exactly one site inward. -/
theorem advance (x y : Int→Bool) (p : Int) (t k : Nat)
    (old : westAt x y p t (k+2)) (center : evol x (t+1) p=evol y (t+1) p) :
    westAt x y p (t+1) (k+1) := by
  constructor
  · intro j small
    cases j with
    | zero => simpa using center
    | succ j =>
      rw [evol,evol,show p-((j+1:Nat):Int)-1=p-((j+2:Nat):Int) by omega,
        show p-((j+1:Nat):Int)+1=p-(j:Int) by omega,
        old.1 (j+2) (by omega),old.1 (j+1) (by omega),old.1 j (by omega)]
  · rw [evol,evol,show p-((k+1:Nat):Int)-1=p-((k+2:Nat):Int) by omega,
      show p-((k+1:Nat):Int)+1=p-(k:Int) by omega,old.1 (k+1) (by omega),old.1 k (by omega)]
    exact fun eq=>old.2 (Bool.xor_left_inj.mp eq)

/-- A west discrepancy advances at exactly one site per tick throughout
any finite common center history, with agreement everywhere closer to p. -/
theorem front (x y : Int→Bool) (p : Int) (h : Nat) (init : westAt x y p 0 (h+1))
    (center : ∀s≤h,evol x s p=evol y s p) :
    ∀t k : Nat,t+k=h → westAt x y p t (k+1) := by
  intro t
  induction t with
  | zero => rintro k hk;simpa [←hk] using init
  | succ t ih => intro k hk; exact advance x y p t k (ih (k+1) (by omega)) (center _ (by omega))

/-- The horizon endpoint is essential. Through h common center ticks (ages
0 through h), the two traces have equal masks before h. At h exactly one
of the mask and the next center differs. -/
theorem alternatives (x y : Int→Bool) (p : Int) (h : Nat) (init : westAt x y p 0 (h+1))
    (center : ∀s≤h,evol x s p=evol y s p) :
    (∀s<h,orCol x p s=orCol y p s) ∧
    (orCol x p h≠orCol y p h ↔ evol x (h+1) p=evol y (h+1) p) := by
  have move:=front x y p h init center
  constructor
  · intro s small
    have west:=(move s (h-s) (by omega)).1 1 (by omega)
    change evol x s (p-1)=evol y s (p-1) at west
    rw [evol_left',evol_left',center _ (by omega)] at west
    exact Bool.xor_right_inj.mp west
  · have west:=(move h 0 (by omega)).2
    change evol x h (p-1)≠evol y h (p-1) at west
    rw [evol_left',evol_left'] at west
    exact (by decide : ∀ a b c d : Bool,xor a b≠xor c d → (b≠d ↔ a=c)) _ _ _ _ west

/-- Bidirectional, with exactly the center prefix 0,...,h+1 as input.
No hypothesis on later ages or on either infinite exterior. -/
theorem first_iff (x y : Int→Bool) (p : Int) (h : Nat)
    (center : ∀s≤h+1,evol x s p=evol y s p) :
    maskAt x y p h ↔ westAt x y p 0 (h+1) := by
  constructor
  · rintro ⟨early,fork⟩
    obtain ⟨near,dis⟩:=BranchAncestry.first x y p h center early fork
    exact ⟨fun j hj=>near _ (by omega),dis⟩
  · intro init
    have q:=alternatives x y p h init (fun s hs=>center _ (by omega))
    exact ⟨q.1,q.2.mpr (center _ le_rfl)⟩

end Rule30Submission.Timing
