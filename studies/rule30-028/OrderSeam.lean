import Order

namespace Rule30Submission.OrderSeam
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Diagonals
open Rule30Submission.SourceMemory Rule30Submission.MovingPoly Rule30Submission.Flux
open Rule30Submission.Joined Rule30Submission.Order Rule30Submission.Scale

/-- The two diagonals in coordinates relative to restart age. -/
def shell (v : Field) (j s : Nat) :=
  xor (evol v s ((s:Int)+j)) (evol v s (-((s:Int)+j)))

def restartSeam (v : Field) (d : Nat) :=
  xor (action (d-1) (shell v 1) 0)
    (xor (action (d-2) (shell v 0) 1) (action (d-2) (shell v 0) 0))

private theorem support (n a b : Nat) (f g : Nat→Bool)
    (same : ∀ i, 2*i≤n → f (a+i)=g (b+i)) : action n f a=action n g b := by
  induction n using Nat.twoStepInduction generalizing a b with
  | zero => change f a=g b; simpa only [Nat.add_zero] using same 0 (by omega)
  | one => change f a=g b; simpa only [Nat.add_zero] using same 0 (by omega)
  | more n ih jh =>
    change xor (action (n+1) f a) (xor (action n f (a+1)) (action n f a))=_
    rw [jh a b (fun i h => same i (by omega)),ih a b (fun i h => same i (by omega)),
      ih (a+1) (b+1) (fun i h => by
        simpa only [Nat.add_assoc] using same (1+i) (by omega))]
    rfl

-- Every even mask A_(2h) has a unit leading coefficient at lag h.
private theorem extremal (h a : Nat) (f g : Nat→Bool)
    (early : ∀ i<h, f (a+i)=g (a+i)) :
    xor (action (2*h) f a) (action (2*h) g a)=xor (f (a+h)) (g (a+h)) := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    have odd := support (2*h+1) a a f g (fun i hi => early i (by omega))
    have low := support (2*h) a a f g (fun i hi => early i (by omega))
    have top := ih (a+1) (fun i hi => by simpa only [Nat.add_assoc] using early (1+i) (by omega))
    change xor (xor (action (2*h+1) f a) (xor (action (2*h) f (a+1)) (action (2*h) f a)))
      (xor (action (2*h+1) g a) (xor (action (2*h) g (a+1)) (action (2*h) g a)))=_
    rw [odd,low]
    simpa only [show a+(h+1)=a+1+h by omega,Bool.xor_left_comm,Bool.xor_comm] using
      (by cases action (2*h+1) g a <;> cases action (2*h) g a <;>
          simpa [Bool.xor_left_comm,Bool.xor_comm] using top :
        xor (xor (action (2*h+1) g a) (xor (action (2*h) f (a+1)) (action (2*h) g a)))
            (xor (action (2*h+1) g a) (xor (action (2*h) g (a+1)) (action (2*h) g a))) =
            xor (f (a+1+h)) (g (a+1+h)))

private theorem base (A s : Nat) (x : Int) : evol (cell A) s x=cell (A+s) x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [evol,cell,ih]; rfl

theorem corresponds (d : Nat) (wide : 2≤d) :
    restartSeam (cell (18+d)) d=seam (d-2) (18+d) := by
  let A:=18+d
  have row (j i : Nat) (hj : j≤1) : shell (cell A) j i=difference (A-j) (A+i) := by
    rw [shell,base,base]
    simp only [difference,R,D]
    congr 2 <;> dsimp [A] at * <;> omega
  have bound (j b n : Nat) (hj : j≤1) :
      action n (shell (cell A) j) b=action n (difference (A-j)) (A+b) := by
    apply support
    intro i _
    rw [row _ _ hj,show A+b+i=A+(b+i) by omega]
  unfold restartSeam seam
  change xor (action _ (shell (cell A) 1) 0) (xor (action _ (shell (cell A) 0) 1) (action _ (shell (cell A) 0) 0))=_
  rw [bound _ _ _ (by omega),bound _ _ _ (by omega),bound _ _ _ (by omega)]
  simp only [Nat.add_zero,Nat.sub_zero]
  rw [show d-2+1=d-1 by omega,show 19+(d-2)=A-1 by dsimp [A]; omega,
    show 20+(d-2)=A by dsimp [A]; omega]

theorem seam_bit (d : Nat) (w e : Bool) (large : 256≤d) (phase : 256∣d) :
    restartSeam (probe d w e) d=xor (seam (d-2) (18+d)) w := by
  let A:=18+d
  let u:=probe d w e
  let v:=cell A
  have init (j s : Nat) (h : 2*s+j<d) : shell u j s=shell v j s := by
    simp only [shell,u,v,A,base,
      strict d s ((s:Int)+j) w e large phase (by rw [abs_of_nonneg (by omega)]; omega),
      strict d s (-((s:Int)+j)) w e large phase (by rw [abs_neg,abs_of_nonneg (by omega)]; omega)]
  obtain ⟨k,hk⟩ := phase
  let m:=d/2
  have dm : d=2*m := by dsimp [m]; omega
  have flank : xor (shell u 0 m) (shell v 0 m)=w := by
    have data := inward_rows d m w e large ⟨_,hk⟩ (by omega) (by omega)
    dsimp only [u,v,A,shell]
    simp only [Nat.cast_zero,Int.add_zero]
    -- Keep coordinates as ±m when rewriting both data and readouts.
    simp only [show (d:Int)-m=(m:Int) by omega,show -(d:Int)+m= -(m:Int) by omega] at data ⊢
    rw [data.1,data.2,base,base]
    exact (by decide : ∀ a b c : Bool,xor (xor a (xor b c)) (xor a b)=c) _ _ _
  have one := support (d-1) 0 0 (shell u 1) (shell v 1) (fun i h => by
    rw [Nat.zero_add]; exact init 1 i (by omega))
  have zero := support (d-2) 0 0 (shell u 0) (shell v 0) (fun i h => by
    rw [Nat.zero_add]; exact init 0 i (by omega))
  have last := extremal (m-1) 1 (shell u 0) (shell v 0) (fun i h => init 0 (1+i) (by omega))
  rw [show 1+(m-1)=m by omega,flank,show 2*(m-1)=d-2 by omega] at last
  rw [←corresponds d (by omega)]
  change restartSeam u d=xor (restartSeam v d) w
  unfold restartSeam
  rw [one,zero]
  revert last
  exact (by decide : ∀ a b c h k : Bool,xor a b=k →
    xor c (xor a h)=xor (xor c (xor b h)) k) _ _ _ _ _

def restartCore (v : Field) (s : Nat) (x : Int) :=
  if |x|≤(s:Int) then Rule30Submission.Collision.bond v s x else false

private theorem translateTime (q : Nat→Field) (d A s : Nat) (x : Int) :
    response (fun j => q (A+j)) d s x=response q d (A+s) x := by
  induction d using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more d ih jh =>
    rw [response,response,jh,jh,ih,show A+(s+1)=A+s+1 by omega]

theorem core_fixed (d : Nat) (w e : Bool) (large : 256≤d) (phase : 256∣d) :
    response (restartCore (probe d w e)) d 0 0 =
      response (Interior.core (18+d)) d (18+d) 0 := by
  rw [←show 18+d+0=18+d by omega,←translateTime (Interior.core _) d (18+d) 0 0]
  apply Interior.causal
  intro s y lo hi
  simp only [Nat.zero_add,Nat.add_zero,restartCore,Interior.core]
  by_cases hit : |y|≤(s:Int)
  · rw [ite_eq_left hit,ite_eq_left (by omega : |y|≤((18+d+s:Nat):Int)-(18+d:Nat))]
    exact inner_bonds _ _ _ _ _ large phase hit (by
      by_cases h : 0≤y
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (by omega : y<0)]; omega)
  · rw [ite_eq_right hit,ite_eq_right (by omega : ¬|y|≤((18+d+s:Nat):Int)-(18+d:Nat))]

/-- The simultaneous four-setting test. The genuine initial row has ordered
    endpoints (1,0). Switching its western endpoint changes both the first
    causal center and the seam; the masked nonlinear core has the same read
    for all settings. -/
theorem table (d : Nat) (large : 256≤d) (phase : 256∣d) :
    (cell (18+d) (-(d:Int))=true ∧ cell (18+d) (d:Int)=false) ∧
    ∀ w e, evol (probe d w e) d 0=xor (cell (18+d+d) 0) w ∧
      restartSeam (probe d w e) d=xor (seam (d-2) (18+d)) w ∧
      response (restartCore (probe d w e)) d 0 0=response (Interior.core (18+d)) d (18+d) 0 :=
  ⟨ordered d large phase,fun w e => ⟨center d w e large phase,seam_bit d w e large phase,
    core_fixed d w e large phase⟩⟩

end Rule30Submission.OrderSeam
