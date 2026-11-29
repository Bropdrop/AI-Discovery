import Joined

namespace Rule30Submission.Interior
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Region
open Rule30Submission.RayAction Rule30Submission.EastFold Rule30Submission.Diamond
open Rule30Submission.Joined

-- Only sites satisfying both strict light-cone inequalities can influence a diamond.
theorem causal (q v : Nat → Field) (d t : Nat) (x : Int)
    (agree : ∀ (s : Nat) (y : Int), y-x+s<d → x-y+s<d → q (t+s) y=v (t+s) y) :
    response q d t x=response v d t x := by
  induction d using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => exact agree 0 x (by omega) (by omega)
  | more n ih jh =>
    have a : response q (n+1) (t+1) x=response v (n+1) (t+1) x := by
      apply jh
      intro s y h₁ h₂
      simpa only [show t+1+s=t+(s+1) by omega] using
        (agree (s+1) y (by omega) (by omega))
    have b : response q (n+1) t x=response v (n+1) t x :=
      jh t (fun s y h₁ h₂ => agree _ _ (by omega) (by omega))
    have c : response q n t x=response v n t x :=
      ih t (fun s y h₁ h₂ => agree _ _ (by omega) (by omega))
    have dl : q t (x-(n+1:Nat))=v t (x-(n+1:Nat)) := agree 0 _ (by omega) (by omega)
    have dr : q t (x+(n+1:Nat))=v t (x+(n+1:Nat)) := agree 0 _ (by omega) (by omega)
    simp only [response,a,b,c,dl,dr]

private theorem pair_site (h t : Nat) (x : Int) (age : h<t) :
    pairInput h t x = (if |x|=(t:Int)-h then Q t x else false) := by
  change xor (decide (x=(t:Int)-h) && Q t ((t:Int)-h))
    (decide (-x=(t:Int)-h) && Q t ((h:Int)-t))=_
  by_cases pos : 0≤x
  · rw [abs_of_nonneg pos,decide_eq_false (by omega : -x≠(t:Int)-h)]
    by_cases e : x=(t:Int)-h
    · rw [ite_eq_left e,decide_eq_true e,e]; simp
    · rw [ite_eq_right e,decide_eq_false e]; simp
  · rw [abs_of_neg (by omega : x<0),decide_eq_false (by omega : x≠(t:Int)-h)]
    by_cases e : -x=(t:Int)-h
    · rw [ite_eq_left e,decide_eq_true e,show (h:Int)-t=x by omega]; simp
    · rw [ite_eq_right e,decide_eq_false e]; simp

theorem strip_site (k t : Nat) (x : Int) (age : 19+k<t) :
    strip k t x = (if (t:Int)-(19+k:Nat)≤|x| ∧ |x|≤(t:Int)-19 then Q t x else false) := by
  induction k with
  | zero =>
    rw [Joined.strip,pair_site _ _ _ (by omega)]
    congr 1; exact propext (by omega)
  | succ k ih =>
    change xor (Joined.strip k t x) (pairInput (19+(k+1)) t x)=_
    rw [ih (by omega),pair_site _ _ _ age]
    by_cases inner : |x|=(t:Int)-(19+(k+1):Nat)
    · rw [ite_eq_left inner,ite_eq_right (by omega : ¬((t:Int)-(19+k:Nat)≤|x| ∧ |x|≤(t:Int)-19)),
        ite_eq_left (by omega : (t:Int)-(19+(k+1):Nat)≤|x| ∧ |x|≤(t:Int)-19),Bool.false_xor]
    · rw [ite_eq_right inner,Bool.xor_false]
      congr 1; exact propext (by omega)

def core (A : Nat) (t : Nat) : Field :=
  fun x => if |x|≤(t:Int)-A then Q t x else false

theorem decompose (d : Nat) (hd : 2≤d) :
    bonds d (18+d) 0 = xor (response (strip (d-2)) d (18+d) 0)
      (response (core (18+d)) d (18+d) 0) := by
  have eqn (n t : Nat) : response Q n t 0=bonds n t 0 := by
    induction n using Nat.twoStepInduction generalizing t with
    | zero => rfl
    | one => rfl
    | more n ih jh => simp only [response,bonds,ih,jh]
  rw [←eqn,←Region.linear]
  apply causal
  intro s y h₁ h₂
  have cap : |y|+(s:Int)<d := by
    by_cases e : 0≤y
    · rw [abs_of_nonneg e]; omega
    · rw [abs_of_neg (by omega : y<0)]; omega
  rw [add,strip_site _ _ _ (by omega)]
  unfold core
  by_cases e : |y|≤(s:Int)
  · rw [ite_eq_left (by omega : |y|≤((18+d+s:Nat):Int)-(18+d:Nat)),
      ite_eq_right (by omega : ¬(((18+d+s:Nat):Int)-(19+(d-2):Nat)≤|y| ∧ |y|≤((18+d+s:Nat):Int)-19))]
    simp
  · rw [ite_eq_right (by omega : ¬|y|≤((18+d+s:Nat):Int)-(18+d:Nat)),
      ite_eq_left (by omega : ((18+d+s:Nat):Int)-(19+(d-2):Nat)≤|y| ∧ |y|≤((18+d+s:Nat):Int)-19)]
    simp

theorem corner_core (d : Nat) (large : 256≤d) (phase : 256∣d) :
    bonds d (18+d) 0 = xor (!(seam (d-2) (18+d))) (response (core (18+d)) d (18+d) 0) := by
  rw [decompose d (by omega),corner_strip _ _ large phase (by omega)]

end Rule30Submission.Interior
