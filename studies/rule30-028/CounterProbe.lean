import CounterLift

namespace Rule30Submission.CounterProbe
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals
open Rule30Submission.Collision Rule30Submission.CounterLift

def packet (w : Nat) (a b : Bool) (x : Int) : Bool :=
  if x= -(w:Int)-1 then true else if x= -(w:Int) then a else if x=(w:Int) then b else false

noncomputable def seed (A w : Nat) (a b : Bool) : Row :=
  (patch (packet w a b) A (4*w+10)).choose

theorem bounded (A w : Nat) (a b : Bool) : Bounded (seed A w a b) :=
  (patch (packet w a b) A (4*w+10)).choose_spec.1

theorem restart (A w : Nat) (a b : Bool) (s : Nat) (x : Int) (lo : -(4*(w:Int)+10)≤x-s)
    (hi : x+s≤4*(w:Int)+10) : evol (seed A w a b) (A+s) x=evol (packet w a b) s x := by
  rw [shift]
  exact light _ _ _ _ (fun z l r => (patch (packet w a b) A (4*w+10)).choose_spec.2 z (by omega) (by omega))

def mix (f : Bool → Bool → Bool) := xor (xor (f false false) (f true false))
  (xor (f false true) (f true true))

theorem plus (f g : Bool → Bool → Bool) :
    mix (fun a b => xor (f a b) (g a b))=xor (mix f) (mix g) := by
  simp [mix,Bool.xor_left_comm,Bool.xor_comm]

theorem mixL (f : Bool → Bool → Bool) (h : ∀ b, f false b=f true b) : mix f=false := by
  simp [mix,h]

theorem mixR (f : Bool → Bool → Bool) (h : ∀ a, f a false=f a true) : mix f=false := by
  simp [mix,h]

private theorem noL (w s : Nat) (b : Bool) (x : Int) (lo : -(w:Int)<x-s) :
    evol (packet w false b) s x=evol (packet w true b) s x := by
  apply light
  intro z h k
  simp [packet,show z≠ -(w:Int) by omega]

private theorem noR (w s : Nat) (a : Bool) (x : Int) (lo : x+s<(w:Int)) :
    evol (packet w a false) s x=evol (packet w a true) s x := by
  apply light
  intro z h k
  simp [packet,show z≠ (w:Int) by omega]

theorem early_cell (A w s : Nat) (x : Int) (short : s<w) (lo : -(3*(w:Int)+9)≤x)
    (hi : x≤3*(w:Int)+9) : mix (fun a b => evol (seed A w a b) (A+s) x)=false := by
  simp only [restart A w _ _ s x (by omega) (by omega)]
  by_cases h : x+s<(w:Int)
  · exact mixR _ (fun a => noR w s a x h)
  · exact mixL _ (fun b => noL w s b x (by omega))

theorem early_bond (A w s : Nat) (x : Int) (short : s<w) (lo : -(3*(w:Int)+9)≤x)
    (hi : x≤3*(w:Int)+9) : mix (fun a b => bond (seed A w a b) (A+s) x)=false := by
  simp only [bond,restart A w _ _ s x (by omega) (by omega),
    restart A w _ _ s (x+1) (by omega) (by omega)]
  by_cases h : x+1+s<(w:Int)
  · apply mixR
    intro a
    rw [noR w s a x (by omega),noR w s a (x+1) h]
  · apply mixL
    intro b
    rw [noL w s b x (by omega),noL w s b (x+1) (by omega)]

private theorem blank (s : Nat) (x : Int) : evol (fun _ => false) s x=false := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp [evol,ih,rule]

-- The right neighbor of the terminal center sees only the eastern option:
-- white vacuum if absent, the first inner western diagonal if present.
private theorem right_tip (w : Nat) (pos : 0<w) (a b : Bool) :
    evol (packet w a b) w 1=b := by
  cases b with
  | false =>
    apply Eq.trans _ (blank w 1)
    apply light
    intro z l r
    simp [packet,show z≠ -(w:Int)-1 by omega,show z≠ -(w:Int) by omega]
  | true =>
    have eq : evol (packet w a true) w 1=evol (one (w:Int)) w 1 := by
      apply light
      intro z l r
      simp [packet,one,show z≠ -(w:Int)-1 by omega,show z≠ -(w:Int) by omega]
    rw [eq,translate]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
    exact D_one n

theorem terminal_bond (A w : Nat) (pos : 0<w) :
    mix (fun a b => bond (seed A w a b) (A+w) 0)=true := by
  simp only [bond,Int.zero_add,restart A w _ _ w 0 (by omega) (by omega),
    restart A w _ _ w 1 (by omega) (by omega),right_tip w pos,mix,Bool.and_false,Bool.and_true,
    Bool.xor_self,Bool.false_xor]
  have h := tip_flip (packet w false true) (packet w true true) w 0
    (fun z l r => by simp [packet,show z≠ -(w:Int) by omega])
    (by simp [packet,show -(w:Int) ≠ -(w:Int)-1 by omega])
  exact (by decide : ∀ p q : Bool, p≠q → xor p q=true) _ _ h

end Rule30Submission.CounterProbe
