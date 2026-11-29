import R018

namespace Rule30Submission.LineageBlocks
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Blocks

/-- A readout at the same reflected pair of physical sites for every descendant.
    'wait' transports the completed block to the common ending age. -/
def hit (A n delay H h : Nat) :=
  let z := run (net A n) delay
  xor (z ((h:Int)-H)) (z ((H:Int)-h))

private theorem sum_run (a b : Field) (t : Nat) : run (add a b) t=add (run a t) (run b t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih]
    funext x
    simp [run,L,three,add,Bool.xor_left_comm,Bool.xor_comm]

private theorem compose (z : Field) (a b : Nat) : run (run z a) b=run z (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L ih

/-- Both children are evaluated after transport to the parent's fixed readout. -/
theorem split (A n m delay H h : Nat) :
    hit A (n+m) delay H h =
      xor (hit A n (m+delay) H h) (hit (A+n) m delay H h) := by
  simp only [hit,aligned_split A n m,sum_run,add,compose]
  simp [Bool.xor_left_comm,Bool.xor_comm]

def chain (A p delay H h : Nat) : Nat → Prop
  | 0 => hit A p delay H h=true
  | r+1 => hit A (2^(r+1)*p) delay H h=true ∧
      (chain A p (2^r*p+delay) H h r ∨ chain (A+2^r*p) p delay H h r)

private theorem descend (A p r delay H h : Nat) (on : hit A (2^r*p) delay H h=true) :
    chain A p delay H h r := by
  induction r generalizing A delay with
  | zero => simpa only [chain,pow_zero,one_mul] using on
  | succ r ih =>
    refine ⟨on,?_⟩
    rw [show 2^(r+1)*p=2^r*p+2^r*p by rw [Nat.pow_succ]; ring,split] at on
    rcases (by decide : ∀ a b : Bool, xor a b=true → a=true ∨ b=true) _ _ on with u|v
    · exact Or.inl (ih _ _ u)
    · exact Or.inr (ih _ _ v)

private theorem selectBlock (A m n delay H h : Nat) (on : hit A (n*m) delay H h=true) :
    ∃ j<n, hit (A+j*m) m ((n-1-j)*m+delay) H h=true := by
  induction n generalizing delay with
  | zero =>
    have q : ∀ s, run (fun _ => false) s=fun _ => false := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih => rw [run,ih]; rfl
    simp [hit,net,q] at on
  | succ n ih =>
    rw [Nat.succ_mul,split] at on
    rcases (by decide : ∀ a b : Bool, xor a b=true → a=true ∨ b=true) _ _ on with u|v
    · obtain ⟨j,hj,c⟩ := ih _ u
      exact ⟨j,by omega,by
        rwa [show (n+1-1-j)*m+delay=(n-1-j)*m+(m+delay) by
          rw [show n+1-1-j=(n-1-j)+1 by omega,Nat.succ_mul]; omega]⟩
    · exact ⟨n,by omega,by simpa only [Nat.add_sub_cancel,Nat.sub_self,Nat.zero_mul,Nat.zero_add] using v⟩

/-- For every aligned phase and every finite scale depth there are arbitrarily
    late blocks with a nested chain of unit readouts. All the selected blocks
    are real emissions, transported to one and the same reflected pair. -/
theorem late_chain (phase p r T : Nat) (pos : 0<p) :
    ∃ j delay H h : Nat, T≤phase+j*(2^r*p) ∧
      H=phase+j*(2^r*p)+2^r*p+delay ∧ chain (phase+j*(2^r*p)) p delay H h r := by
  let m:=2^r*p
  have mp : 0<m := Nat.mul_pos (Nat.two_pow_pos r) pos
  let A:=phase+T*m
  obtain ⟨h,k,_,_,prop⟩ := protected_blocks A 0
  let n:=2^k
  let H:=A+n*m
  have e := (prop m mp).2
  have all_hit : hit A (n*m) 0 H h=true := by
    rw [Nat.mul_comm m (2^k)] at e
    change edges (net A (n*m)) H h=(true,false) at e
    have l := congrArg Prod.fst e
    have z := congrArg Prod.snd e
    change (net A (n*m)) ((h:Int)-H)=true at l
    change (net A (n*m)) ((H:Int)-h)=false at z
    simp [hit,run,l,z]
  obtain ⟨j,hj,selected⟩ := selectBlock _ _ _ _ _ _ all_hit
  let delay:=(n-1-j)*m
  have atAge : phase+(T+j)*m=A+j*m := by dsimp [A]; rw [Nat.add_mul]; omega
  refine ⟨T+j,delay,H,h,?_,?_,?_⟩
  · change T≤phase+(T+j)*m
    have bound := Nat.mul_le_mul_left T (show 1≤m by omega)
    rw [Nat.add_mul]; omega
  · change H=phase+(T+j)*m+m+delay
    rw [atAge]
    dsimp [H,delay]
    have eqn : n=j+1+(n-1-j) := by omega
    calc A+n*m=A+(j+1+(n-1-j))*m := congrArg (fun y => A+y*m) eqn
         _ = _ := by ring
  · change chain (phase+(T+j)*m) p delay H h r
    rw [atAge]
    exact descend _ _ _ _ _ _ (by simpa only [Nat.add_zero] using selected)

end Rule30Submission.LineageBlocks
