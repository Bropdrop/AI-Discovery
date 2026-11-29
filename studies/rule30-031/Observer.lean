import R030
import Mathlib.Data.Fintype.Pigeonhole

namespace Rule30Submission.Observer
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30Submission.SourceMemory Rule30Submission.SourceDecoder

/-- A fixed XOR of two neighboring genuine emissions. -/
def signal (u : History) (x : Int) (t : Nat) :=
  xor (emission u t (x-3)) (emission u (t+1) (x-2))

private theorem fall (u : History) (law : Genuine u) (t : Nat) (x : Int) :
    emission u t (x-1)=(u t x && !u (t+1) x) := by
  rw [emission,sub_add_cancel,law]
  exact (by decide : ∀ a b c : Bool, (a && b)=(b && !rule a b c)) _ _ _

/-- The two genuine bond rows give the temporal difference of the second
    western cell except at the simultaneous western/central white gate. -/
theorem gated (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    signal u x t=xor (u t (x-2)) ((u t (x-1) || u t x) && u (t+1) (x-2)) := by
  rw [signal,show x-3=x-2-1 by omega,fall u law,emission,show x-2+1=x-1 by omega,
    law t (x-1),show x-1-1=x-2 by omega,sub_add_cancel]
  exact (by decide : ∀ k k' l c : Bool,
    xor (k && !k') (k' && rule k l c)=xor k ((l || c) && k')) _ _ _ _

private def reading (l v w c d : Bool) :=
  xor (xor v (l || c)) ((l || c) && xor w (v || d))

private theorem measured (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    signal u x t=reading (u t (x-1)) (u (t+1) (x-1)) (u (t+2) (x-1)) (u t x) (u (t+1) x) := by
  have left (i : Nat) : u i (x-2)=xor (u (i+1) (x-1)) (u i (x-1) || u i x) := by
    rw [law i (x-1),show x-1-1=x-2 by omega,sub_add_cancel]
    exact (by decide : ∀ k l c : Bool,k=xor (rule k l c) (l || c)) _ _ _
  rw [gated u law,left t,left (t+1)]
  rfl

/-- Advance the two-bit western state. The two reset cases use the Rule 30
    evolution of the true eastern neighbor during white center ticks. -/
def advanceLeft (l v c d e f h j : Bool) :=
  if l || c then xor (xor h v) (!(v || d))
  else if !(v || d) then j
  else if d then xor f e else !f

theorem advance (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    u (t+2) (x-1)=advanceLeft (u t (x-1)) (u (t+1) (x-1))
      (u t x) (u (t+1) x) (u (t+2) x) (u (t+3) x)
      (signal u x t) (signal u x (t+1)) := by
  rw [measured u law x t,measured u law x (t+1)]
  have east (s : Nat) : u (s+1) (x+1)=rule (u s x) (u s (x+1)) (u s (x+2)) := by
    rw [law,add_sub_cancel_right,show x+1+1=x+2 by omega]
  have cent (s : Nat) : u (s+1) x=rule (u s (x-1)) (u s x) (u s (x+1)) := law _ _
  simp only [show t+1+2=t+3 by omega,show t+1+1=t+2 by omega]
  rw [show t+3=t+2+1 by omega,cent (t+2),show t+2=t+1+1 by omega,cent (t+1),east (t+1),
      cent t,east t]
  exact (by decide : ∀ l v w z c r s b : Bool,
    let d := rule l c r; let e := rule v d (rule c r s)
    let f := rule w e (rule d (rule c r s) b)
    w=advanceLeft l v c d e f (reading l v w c d) (reading v w z d e)) _ _ _ _ _ _ _ _

private theorem success (x : Int) (t : Nat) : cell (t+2) (x-1)=advanceLeft
    (cell t (x-1)) (cell (t+1) (x-1)) (cell t x) (cell (t+1) x) (cell (t+2) x) (cell (t+3) x)
    (signal cell x t) (signal cell x (t+1)) := advance cell (fun _ _ => rfl) _ _

/-- An observer using a finite periodic drive has an eventually periodic
    output. Here the drive is exactly the center and the single bond XOR. -/
private theorem periodic_left (x : Int) (T p : Nat) (hp : 0<p)
    (drive : Nat → Bool) (update : Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool→Bool)
    (recurrence : ∀t,cell (t+2) (x-1)=update (cell t (x-1)) (cell (t+1) (x-1))
      (cell t x) (cell (t+1) x) (cell (t+2) x) (cell (t+3) x) (drive t) (drive (t+1)))
    (c : ∀t≥T,cell (t+p) x=cell t x) (h : ∀t≥T,drive (t+p)=drive t) :
    EventuallyPeriodic (fun t => cell t (x-1)) := by
  let state (n : Fin 5) := (cell (T+n.val*p) (x-1),cell (T+n.val*p+1) (x-1))
  obtain ⟨i,j,ne,eqn⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by decide)
  have ordered : ∃ i j : Nat,i<j ∧
      cell (T+i*p) (x-1)=cell (T+j*p) (x-1) ∧
      cell (T+i*p+1) (x-1)=cell (T+j*p+1) (x-1) := by
    have a := congrArg Prod.fst eqn
    have b := congrArg Prod.snd eqn
    rcases lt_or_gt_of_ne ne with u|u
    · exact ⟨i,j,u,a,b⟩
    · exact ⟨j,i,u,a.symm,b.symm⟩
  obtain ⟨i,j,lt,a,b⟩ := ordered
  let A:=T+i*p
  let D:=(j-i)*p
  have dpos : 0<D := Nat.mul_pos (by omega) hp
  have time : A+D=T+j*p := by
    dsimp [A,D]; rw [Nat.sub_mul]; have z := Nat.mul_le_mul_right p (show i≤j by omega); omega
  have c' (n : Nat) : cell (A+n+D) x=cell (A+n) x := periodic_mul (T:=T) (P:=p) (f:=fun t=>cell t x) c (j-i) (A+n) (by dsimp [A]; omega)
  have h' (n : Nat) : drive (A+n+D)=drive (A+n) := periodic_mul (T:=T) (P:=p) (f:=drive) h (j-i) (A+n) (by dsimp [A]; omega)
  have copy (n : Nat) : cell (A+n+D) (x-1)=cell (A+n) (x-1) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa only [Nat.add_zero,time] using a.symm
    | one => simpa only [show A+1+D=T+j*p+1 by omega] using b.symm
    | more n prev last =>
      rw [show A+(n+2)+D=(A+n+D)+2 by omega,show A+(n+2)=A+n+2 by omega,recurrence (A+n+D),recurrence (A+n)]
      rw [show A+n+D+1=A+(n+1)+D by omega,show A+n+D+2=A+(n+2)+D by omega,
        show A+n+D+3=A+(n+3)+D by omega,prev,last,c' n,c' (n+1),c' (n+2),c' (n+3),h' n,h' (n+1)]
      simp only [Nat.add_assoc]
  exact ⟨A,D,dpos,fun t ht => by simpa only [show A+(t-A)=t by omega] using copy (t-A)⟩

theorem no_cancellation (x : Int) (centerPer : EventuallyPeriodic (fun t => cell t x)) :
    ¬EventuallyPeriodic (signal cell x) := by
  intro sourcePer
  obtain ⟨T,p,pos,c,h⟩ := common_period centerPer sourcePer
  exact jen x (x-1) (by omega) ⟨centerPer,periodic_left x T p pos _ _ (success x) c h⟩

theorem mismatch (x : Int) (centerPer : EventuallyPeriodic (fun t => cell t x))
    (p T : Nat) (pos : 0<p) :
    ∃ t≥T, xor (xor (Q (t+p) (x-3)) (Q t (x-3)))
      (xor (Q (t+1+p) (x-2)) (Q (t+1) (x-2)))=true := by
  by_contra! none
  apply no_cancellation x centerPer
  refine ⟨T,p,pos,?_⟩
  intro t ht
  have no := none t ht
  change xor (Q (t+p) (x-3)) (Q (t+p+1) (x-2))=xor (Q t (x-3)) (Q (t+1) (x-2))
  rw [show t+p+1=t+1+p by omega]
  exact (by decide : ∀ a b c d : Bool,xor (xor a b) (xor c d)≠true →
    xor a c=xor b d) _ _ _ _ no

/-- The complete two-tick response at a specified spatial site. -/
def compressed (u : History) (x : Int) (t : Nat) :=
  Scale.response (emission u) 2 t (x-2)

/-- The two extra terms that distinguish the complete forcing from the
    staggered two-bond measurement are the actual two falling edges. -/
theorem compressed_split (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    compressed u x t=xor (signal u x t)
      (xor (u t (x-1) && !u (t+1) (x-1)) (u t x && !u (t+1) x)) := by
  rw [compressed,NestTransfer.block,signal,←fall u law t (x-1),←fall u law t x]
  simp only [L,three,show x-2-1=x-3 by omega,show x-2+1=x-1 by omega,
    show x-1-1=x-2 by omega,Bool.xor_comm,Bool.xor_assoc]

def advanceBlock (l v c d e f b j : Bool) :=
  advanceLeft l v c d e f (xor b (xor (l && !v) (c && !d))) (xor j (d && !e))

/-- When the observer needs the second block reading to reset, v is white.
    Thus the unknown falling edge v AND NOT w in the next reading is zero. -/
theorem advance_block (u : History) (law : Genuine u) (x : Int) (t : Nat) :
    u (t+2) (x-1)=advanceBlock (u t (x-1)) (u (t+1) (x-1))
      (u t x) (u (t+1) x) (u (t+2) x) (u (t+3) x)
      (compressed u x t) (compressed u x (t+1)) := by
  rw [compressed_split u law x t,compressed_split u law x (t+1)]
  exact (advance u law x t).trans ((by decide : ∀ l v w c d e f h j : Bool,
    advanceLeft l v c d e f h j=advanceBlock l v c d e f
      (xor h (xor (l && !v) (c && !d))) (xor j (xor (v && !w) (d && !e)))) _ _ _ _ _ _ _ _ _)

/-- Conditional on periodicity of one singleton column, the complete four
    genuine emissions in its two-tick western block have nonperiodic XOR. -/
theorem compressed_nonperiodic (x : Int) (centerPer : EventuallyPeriodic (fun t=>cell t x)) :
    ¬EventuallyPeriodic (fun t=>Scale.response Q 2 t (x-2)) := by
  intro drivePer
  obtain ⟨T,p,pos,c,h⟩:=common_period centerPer drivePer
  exact jen x (x-1) (by omega) ⟨centerPer,periodic_left x T p pos (compressed cell x)
    advanceBlock (advance_block cell (fun _ _=>rfl) x) c h⟩

end Rule30Submission.Observer
