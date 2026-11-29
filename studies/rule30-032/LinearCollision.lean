import R031Fork

namespace Rule30Submission.LinearCollision
open Rule30Submission SourceMemory Blocks ReservoirCount RecurrentComponent

/-- The actual Rule 150 singleton, observed immediately east of center. -/
def word (k t : Nat) : Word k := fun i => run (point 0) t ((i.val+1:Nat):Int)

private theorem join (f : Field) (a b : Nat) : run f (a+b)=run (run f a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L ih

-- The characteristic-two identity of RULE30-018, Blocks.dyadic.
private theorem jump (k : Nat) (f : Field) : run f (2^k)=skip (2^k) f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,Nat.mul_two,join,ih,ih]
    funext x
    simp only [skip,three,show x-((2^k:Nat):Int)-(2^k:Nat)=x-((2^k+2^k:Nat):Int) by omega,
      show x+((2^k:Nat):Int)+(2^k:Nat)=x+((2^k+2^k:Nat):Int) by omega,
      sub_add_cancel,add_sub_cancel_right,Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
    simp [Bool.xor_left_comm]

private theorem cone (n : Nat) (x : Int) (out : x< -(n:Int) ∨ (n:Int)<x) :
    run (point 0) n x=false := by
  induction n generalizing x with
  | zero => simp [run,point,show x≠0 by omega]
  | succ n ih =>
    change three (run (point 0) n (x-1)) (run (point 0) n x) (run (point 0) n (x+1))=false
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]; rfl

/-- All cells in the original finite central patch return simultaneously
    under any sufficiently wide dyadic jump. -/
theorem copy (t K r : Nat) (far : t+K<2^r) (x : Int) (w : -(K:Int)≤x) (e : x≤K) :
    run (point 0) (t+2^r) x=run (point 0) t x := by
  rw [join,jump]
  change three (run (point 0) t (x-(2^r:Nat))) (run (point 0) t x)
    (run (point 0) t (x+(2^r:Nat)))=_
  rw [cone t (x-(2^r:Nat)) (Or.inl (by omega)),cone t (x+(2^r:Nat)) (Or.inr (by omega))]
  simp [three]

theorem cofinal (k t : Nat) : Cofinal (word k) (word k t) := by
  intro N
  let r:=N+t+k+1
  have grow := Nat.lt_two_pow_self (n:=r)
  refine ⟨t+2^r,by dsimp [r] at *; omega,?_⟩
  funext i
  exact copy t k r (by dsimp [r] at *; omega) _ (by omega) (by omega)

/-- Both words even return one tick apart, with the same dyadic jump. -/
theorem paired (k N : Nat) : ∃ t≥N, word k t=word k 2 ∧ word k (t+1)=word k 3 := by
  let r:=N+k+4
  have grow:=Nat.lt_two_pow_self (n:=r)
  refine ⟨2+2^r,by dsimp [r] at *; omega,?_,?_⟩
  · funext i; exact copy 2 k r (by dsimp [r] at *; omega) _ (by omega) (by omega)
  · rw [show 2+2^r+1=3+2^r by omega]
    funext i; exact copy 3 k r (by dsimp [r] at *; omega) _ (by omega) (by omega)

theorem collision :
    (∀ t, run (point 0) t 0=true) ∧
    word 4 2 ≠ word 4 3 ∧
    shorten (by decide : 2≤4) (word 4 2)=shorten (by decide : 2≤4) (word 4 3) ∧
    (word 4 2 ⟨1,by decide⟩=true) ∧
    Cofinal (word 4) (word 4 2) ∧ Cofinal (word 4) (word 4 3) := by
  have symmetry : mirror (point 0) := by intro x; simp [point]
  refine ⟨fun t=>(mirror_center _ symmetry t).trans (by rfl),?_,?_,?_,cofinal _ _,cofinal _ _⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Rule30Submission.LinearCollision
