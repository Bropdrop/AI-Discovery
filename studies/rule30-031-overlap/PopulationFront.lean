import R031

namespace Rule30Submission.PopulationFront
open Ruliology.CellularAutomata

abbrev Hist := Nat → Nat → Bool

/-- Only the positive columns are evolved here. The boundary at zero is supplied. -/
def Driven (u : Hist) := ∀ t j, u (t+1) (j+1)=Rule30Jen.rule (u t j) (u t (j+1)) (u t (j+2))

-- The part of the initially white interval whose backward cone misses both ends.
private theorem white_inside (u : Hist) (dyn : Driven u) (t j H : Nat)
    (white : ∀ x, j<x → x≤j+2*H → u t x=false) (n x : Nat)
    (left : j+n<x) (right : x+n≤j+2*H) : u (t+n) x=false := by
  induction n generalizing x with
  | zero => exact white _ (by omega) (by omega)
  | succ n ih =>
    obtain ⟨y,rfl⟩ : ∃ y, x=y+1 := ⟨x-1,by omega⟩
    rw [show t+(n+1)=t+n+1 by omega,dyn,
      ih y (by omega) (by omega),ih (y+1) (by omega) (by omega),ih (y+2) (by omega) (by omega)]
    rfl

/-- A black cell followed by 2H white cells sends a black front to the right
    for H ticks even with a freely driven left boundary. -/
theorem tip (u : Hist) (dyn : Driven u) (t j H : Nat) (on : u t j=true)
    (white : ∀ x, j<x → x≤j+2*H → u t x=false) (n : Nat) (le : n≤H) :
    u (t+n) (j+n)=true := by
  induction n with
  | zero => exact on
  | succ n ih =>
    rw [show t+(n+1)=t+n+1 by omega,show j+(n+1)=j+n+1 by omega,dyn,ih (by omega),
      white_inside u dyn t j H white n (j+n+1) (by omega) (by omega),
      white_inside u dyn t j H white n (j+n+2) (by omega) (by omega)]
    rfl

/-- A pulse in an arbitrary boundary word of length P implies that the first
    2P positive sites contain black at one of the two sampling ages. -/
theorem first_sample (u : Hist) (dyn : Driven u) (A P : Nat) (pos : 0<P)
    (pulse : ∃ r<P, u (A+r) 0=true) :
    ∃ t, (t=A ∨ t=A+P) ∧ ∃ x, 0<x ∧ x≤2*P ∧ u t x=true := by
  by_cases now : ∃ x, 0<x ∧ x≤2*P ∧ u A x=true
  · exact ⟨A,Or.inl rfl,now⟩
  let r := Nat.find pulse
  have spec : r<P ∧ u (A+r) 0=true := Nat.find_spec pulse
  have early (s : Nat) (lt : s<r) : u (A+s) 0=false := by
    cases e : u (A+s) 0 with
    | false => rfl
    | true =>
      have : r≤s := Nat.find_min' pulse ⟨by omega,e⟩
      omega
  have quiet (n : Nat) (age : n≤r) (x : Nat) (positive : 0<x) (room : x+n≤2*P) :
      u (A+n) x=false := by
    induction n generalizing x with
    | zero =>
      exact Bool.eq_false_iff.mpr (fun h => now ⟨x,positive,by omega,h⟩)
    | succ n ih =>
      obtain ⟨y,rfl⟩ : ∃ y, x=y+1 := ⟨x-1,by omega⟩
      have see (i : Nat) (enough : i+n≤2*P) : u (A+n) i=false := by
        cases i with
        | zero => exact early n (by omega)
        | succ i => exact ih (by omega) _ (by omega) enough
      rw [show A+(n+1)=A+n+1 by omega,dyn,see y (by omega),see (y+1) (by omega),see (y+2) (by omega)]
      rfl
  have front := tip u dyn (A+r) 0 (P-r) spec.2
    (fun x hx hl => quiet r le_rfl x hx (by omega)) (P-r) le_rfl
  refine ⟨A+P,Or.inr rfl,P-r,by omega,by omega,?_⟩
  simpa only [Nat.zero_add,show A+r+(P-r)=A+P by omega] using front

end Rule30Submission.PopulationFront
