import R032

namespace Rule30Submission.LinearFree
open Rule30Submission.SourceMemory

/-- Change one input bit by a prescribed XOR. -/
private def poke (f : Field) (k : Int) (b : Bool) : Field :=
  fun x => xor (f x) (b && decide (x=k))

/-- An input at k cannot affect earlier right cone endpoints. Exactly on
    the leading diagonal it changes the observation by the same bit. -/
private theorem pivot (f : Field) (k : Int) (b : Bool) (t : Nat) (x : Int) (before : x+t≤k) :
    run (poke f k b) t x=xor (run f t x) (b && decide (x+t=k)) := by
  induction t generalizing x with
  | zero => simp [run,poke]
  | succ t ih =>
    change three (run (poke f k b) t (x-1)) (run (poke f k b) t x) (run (poke f k b) t (x+1))=_
    rw [ih (x-1) (by omega),ih x (by omega),ih (x+1) (by omega)]
    simp only [decide_eq_false (show x-1+t≠k by omega),decide_eq_false (show x+t≠k by omega),
      Bool.and_false,Bool.xor_false,show x+1+t=x+(t+1:Nat) by omega,run,L,three,Bool.xor_assoc]

/-- One observation per distinct right cone endpoint can be set independently.
    The assigned seed is carried by the interval [0,m). -/
private theorem triangular (age : Nat→Nat) (value : Nat→Bool) (m : Nat) :
    ∃ f : Field, (∀ x : Int,x<0 ∨ (m:Int)≤x → f x=false) ∧
      ∀ i<m,run f (age i) ((i:Int)-(age i:Nat))=value i := by
  induction m with
  | zero => exact ⟨fun _=>false,fun _ _=>rfl,by simp⟩
  | succ m ih =>
    obtain ⟨f,quiet,hit⟩:=ih
    let z:=(m:Int)-(age m:Nat)
    let b:=xor (run f (age m) z) (value m)
    refine ⟨poke f m b,?_,?_⟩
    · intro x out
      simp [poke,quiet x (by omega),show x≠(m:Int) by omega]
    · intro i hi
      rw [pivot _ _ _ _ _ (by omega)]
      by_cases eqv : i=m
      · subst i
        simp [b,z,Bool.xor_left_comm,Bool.xor_comm]
      · rw [hit _ (by omega)]
        simp [eqv]

/-- For Rule 150 an arbitrary h-tick center word and an arbitrary width-W
    eastern word at the final age h are jointly realizable, with an explicit
    support interval. The statement includes empty time or space windows. -/
theorem free (h W : Nat) (center : Fin h→Bool) (east : Fin W→Bool) :
    ∃ f : Field, (∀ x : Int,x<0 ∨ (h+W:Nat)<x → f x=false) ∧
      (∀ i : Fin h,run f i.val 0=center i) ∧
      (∀ j : Fin W,run f h ((j.val+1:Nat):Int)=east j) := by
  let age (i : Nat) := min i h
  let value (i : Nat) := if early : i<h then center ⟨i,early⟩ else
    if after : h < i ∧ i ≤ h+W then east ⟨i-h-1,by omega⟩ else false
  obtain ⟨f,quiet,hit⟩:=triangular age value (h+W+1)
  refine ⟨f,fun x hx=>quiet x (by omega),?_,?_⟩
  · intro i
    have hz:=hit i.val (by omega)
    simpa only [age,min_eq_left (Nat.le_of_lt i.isLt),Int.sub_self,value,dite_eq_left i.isLt] using hz
  · intro j
    let n:=h+(j.val+1)
    have after : h<n ∧ n≤h+W := by dsimp [n]; omega
    have hz:=hit n (by omega)
    simpa only [age,min_eq_right (Nat.le_of_lt after.1),show (n:Int)-h=(j.val+1:Nat) by dsimp [n]; omega,
      value,dite_eq_right (show ¬n<h by omega),dite_eq_left after,show n-h-1=j.val by dsimp [n]; omega] using hz

end Rule30Submission.LinearFree
