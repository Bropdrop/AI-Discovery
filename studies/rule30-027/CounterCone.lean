import Collision
import Interior

namespace Rule30Submission.CounterCone
open Ruliology.CellularAutomata Rule30Realization Rule30Jen Rule30Diagonals
open Rule30Submission.Collision Rule30Submission.Scale Rule30Submission.MovingPoly
open Rule30Submission.SourceMemory Rule30Submission.Interior

def cut (v : Row) (A t : Nat) (x : Int) :=
  if |x|≤(t:Int)-A then bond v t x else false

def mir (v : Row) (h t : Nat) := xor (evol v t ((t:Int)-h)) (evol v t ((h:Int)-t))
def seamFor (v : Row) (k A : Nat) :=
  xor (action (k+1) (mir v (19+k)) A)
     (xor (action k (mir v (20+k)) (A+1)) (action k (mir v (20+k)) A))

private theorem sample (h n A : Nat) (f g : Nat → Bool)
    (agree : ∀ j, 2*j≤n → f (A+h*j)=g (A+h*j)) : read h n f A=read h n g A := by
  induction n using Nat.twoStepInduction generalizing A with
  | zero => simpa [MovingPoly.read] using agree 0 (by omega)
  | one => simpa [MovingPoly.read] using agree 0 (by omega)
  | more n ih jh =>
    change xor (read h (n+1) f A) (xor (read h n f (A+h)) (read h n f A))=_
    rw [jh A (fun i w => agree i (by omega)),ih (A+h) (by
      intro i w
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using agree (i+1) (by omega)),
      ih A (fun i w => agree i (by omega))]
    rfl

private theorem white (n : Nat) : R 1 (2*n)=false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega,R_one_succ,R_one_succ,ih]; rfl

private theorem mirror_agrees (N d : Nat) (t : Nat) (r : Int) (h : t≤N)
    (a : evol (one (-(N:Int))) t ((t:Int)-r)=false)
    (b : evol (one (-(N:Int))) t (r-t)=false) (rr : r=(d:Int)) :
    mir (two (-(N:Int)) ((N:Int)+1)) d t = mir (one ((N:Int)+1)) d t := by
  subst r
  simp only [mir,show -(N:Int)=0-(N:Int) by omega,show (N:Int)+1=(0:Int)+1+N by omega,
    cells_before N t 0 _ h] at *
  rw [a,b,Bool.false_xor,Bool.false_xor]

-- Move a second seed into the unique position where its front meets the original
-- at the last sampled source. All sampled seam cells with nonzero weight agree.
theorem same_seam (m : Nat) :
    let d:=4*m+4; let A:=18+d; let N:=A+d-1
    seamFor (two (-(N:Int)) ((N:Int)+1)) (d-2) A =
      seamFor (one ((N:Int)+1)) (d-2) A := by
  dsimp only
  let d:=4*m+4
  let A:=18+d
  let N:=A+d-1
  change seamFor (two (-(N:Int)) ((N:Int)+1)) (d-2) A = _
  let u:=two (-(N:Int)) ((N:Int)+1)
  let v:=one ((N:Int)+1)
  have e (s : Nat) (h : s≤2*m) : mir u (19+(d-2)) (A+s)=mir v (19+(d-2)) (A+s) := by
    apply mirror_agrees N _ _ _ (by dsimp [A,d,N] at *; omega) _ _ rfl
    all_goals apply outside; left; dsimp [A,d,N] at *; omega
  have f (s : Nat) (h : s≤2*m+2) : mir u (20+(d-2)) (A+s)=mir v (20+(d-2)) (A+s) := by
    apply mirror_agrees N _ _ _ (by dsimp [A,d,N] at *; omega) _ _ rfl
    · apply outside; left; dsimp [A,d,N] at *; omega
    · by_cases eq : s=2*m+2
      · rw [translate]
        rw [show ((20+(d-2):Nat):Int)-(A+s:Nat)-(-(N:Int))=((A+s:Nat):Int)-1 by dsimp [A,d,N]; omega]
        change R 1 (A+s)=false
        rw [show A+s=2*(3*m+12) by dsimp [A,d]; omega]
        exact white _
      · apply outside; left; dsimp [A,d,N] at *; omega
  change seamFor u (d-2) A=seamFor v (d-2) A
  unfold seamFor
  congr 1
  · unfold action
    rw [show d-2+1=2*(2*m+1)+1 by dsimp [d]; omega,(read_pair 1 _ _ _).1,(read_pair 1 _ _ _).1]
    apply sample
    intro j h
    apply e _ (by omega)
  · congr 1
    · apply sample
      intro j h
      simpa only [Nat.one_mul,show A+1+j=A+(1+j) by omega] using f (1+j) (by dsimp [d] at *; omega)
    · apply sample
      intro j h
      simpa only [Nat.one_mul] using f j (by dsimp [d] at *; omega)

private theorem zero_response (n t : Nat) (x : Int) :
    response (fun _ _ => false) n t x=false := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,jh,ih,Bool.xor_self]

private def pulse (N t : Nat) (x : Int) := decide (t=N ∧ x=0)

private theorem silent (w A N : Nat) (x : Int) (h : A+w≤N) :
    response (pulse N) w A x=false := by
  rw [←zero_response w A x]
  apply causal
  intro s y lo hi
  exact decide_eq_false (by omega : ¬(A+s=N ∧ y=0))

private theorem tip (w A : Nat) : response (pulse (A+w)) (w+1) A 0=true := by
  induction w generalizing A with
  | zero => simp [response,pulse]
  | succ w ih =>
    rw [response,show A+(w+1)=A+1+w by omega,ih (A+1),silent _ _ _ _ (by omega),
      silent _ _ _ _ (by omega)]
    simp [pulse,show A≠A+1+w by omega]

-- The two translated singleton fronts individually emit nothing inside the
-- diamond. Together they create exactly its last central bond.
theorem distinct_core (A w : Nat) :
    let N:=A+w
    response (cut (one ((N:Int)+1)) A) (w+1) A 0=false ∧
    response (cut (two (-(N:Int)) ((N:Int)+1)) A) (w+1) A 0=true := by
  dsimp only
  let N:=A+w
  have single (s : Nat) (y : Int) (hy : y+s<(w+1:Nat)) : bond (one ((N:Int)+1)) (A+s) y=false := by
    rw [bond,outside _ _ _ (Or.inr (by dsimp [N]; omega)),Bool.false_and]
  have left_ (s : Nat) (y : Int) (hy : -y+s<(w+1:Nat)) : bond (one (-(N:Int))) (A+s) y=false := by
    rw [bond,outside _ _ _ (Or.inl (by dsimp [N]; omega : -(N:Int)<y+1-(A+s:Nat))),Bool.and_false]
  constructor
  · rw [←zero_response (w+1) A 0]
    apply causal
    intro s y h₁ h₂
    change (if |y|≤((A+s:Nat):Int)-A then bond (one ((N:Int)+1)) (A+s) y else false)=false
    rw [single s y (by omega),ite_self]
  · rw [←tip w A]
    apply causal
    intro s y h₁ h₂
    have g := contact N (A+s) 0 y (by dsimp [N]; omega)
    simp only [Int.zero_sub,show (0:Int)+1+N=(N:Int)+1 by omega,left_ s y (by omega),single s y (by omega),Bool.xor_self,Bool.xor_false] at g
    change (if |y|≤((A+s:Nat):Int)-A then bond (two (-(N:Int)) ((N:Int)+1)) (A+s) y else false)=
      decide (A+s=N ∧ y=0)
    rw [g]
    split
    · rfl
    · exact (decide_eq_false (fun e : A+s=N ∧ y=0 => by rcases e with ⟨_,rfl⟩; simp at *)).symm

def border (v : Row) (d A : Nat) := xor (evol v A (-(d:Int))) (evol v A (d:Int))

theorem common_border (m : Nat) :
    let d:=4*m+4; let A:=18+d; let N:=A+d-1
    border (two (-(N:Int)) ((N:Int)+1)) d A=true ∧ border (one ((N:Int)+1)) d A=true := by
  dsimp only
  let d:=4*m+4
  let A:=18+d
  let N:=A+d-1
  change border (two (-(N:Int)) ((N:Int)+1)) d A=true ∧ border (one ((N:Int)+1)) d A=true
  have l : evol (one (-(N:Int))) A (-(d:Int))=false := by
    rw [translate,show -(d:Int)-(-(N:Int))=(A:Int)-1 by dsimp [A,N,d]; omega]
    change R 1 A=false
    rw [show A=2*(2*m+11) by dsimp [A,d]; omega]
    exact white _
  have ll := outside (-(N:Int)) A (d:Int) (Or.inl (by dsimp [A,N,d]; omega))
  have rr := outside ((N:Int)+1) A (-(d:Int)) (Or.inr (by dsimp [A,N,d]; omega))
  have r : evol (one ((N:Int)+1)) A (d:Int)=true := by
    rw [translate,show (d:Int)-((N:Int)+1)= -(A:Int) by dsimp [A,N,d]; omega,cell_left_edge]
  have both (y : Int) := cells_before N A 0 y (by dsimp [N,A,d]; omega)
  simp only [Int.zero_sub,show (0:Int)+1+N=(N:Int)+1 by omega] at both
  simp [border,both,l,ll,rr,r]

theorem singleton_values (A d : Nat) :
    cut (one 0) A = core A ∧ seamFor (one 0) d A = Joined.seam d A := by
  have u (n : Nat) (x : Int) : evol (one 0) n x=cell n x := by simpa using translate 0 n x
  have m (h : Nat) : mir (one 0) h = Flux.difference h := by
    funext t
    simp only [mir,Flux.difference,R,D,u]
  exact ⟨by funext t x; simp only [cut,core,bond,Q,u], by simp only [seamFor,Joined.seam,m]⟩

-- The two genuine histories agree on their asymmetry and their entire seam readout,
-- while their core parities disagree. Width determines the positions of the test seeds.
theorem same_boundary_opposite_core (m : Nat) :
    let d:=4*m+4; let A:=18+d; let N:=A+d-1
    let u:=two (-(N:Int)) ((N:Int)+1); let v:=one ((N:Int)+1)
    border u d A=true ∧ border v d A=true ∧ seamFor u (d-2) A=seamFor v (d-2) A ∧
      response (cut u A) d A 0=true ∧ response (cut v A) d A 0=false := by
  dsimp only
  let d:=4*m+4
  let A:=18+d
  obtain ⟨b,c⟩ := common_border m
  have r := distinct_core A (d-1)
  dsimp only at r
  rw [show d-1+1=d by dsimp [d],show A+(d-1)=A+d-1 by dsimp [d]] at r
  exact ⟨b,c,same_seam m,r.2,r.1⟩

end Rule30Submission.CounterCone
