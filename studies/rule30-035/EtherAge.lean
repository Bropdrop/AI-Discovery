import R034

namespace Rule30Submission.EtherAge
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.ResetTail EtherFork

-- At integer times the ether is a translate of one fixed 36-bit word.
-- The apparent shift 23 is taken modulo the spatial period.
theorem traveling (t x : Int) : reference (t,x)=RayEther.field 0 ((x-23*t)%36) := by
  have finite : ∀ a b : Fin 36, RayEther.field a.val (b.val:Int)=
      RayEther.field 0 (((b.val:Int)-23*(a.val:Int))%36) := by decide +kernel
  have small (u : Nat) : RayEther.field u x=RayEther.field u (x%36) := by
    unfold RayEther.field
    rw [show (-(x%36+(u:Int)))%36=(-(x+(u:Int)))%36 by omega]
  unfold reference
  rw [small]
  let a : Fin 36 := ⟨(t%36).toNat,by omega⟩
  let b : Fin 36 := ⟨(x%36).toNat,by omega⟩
  have e:=finite a b
  simpa only [a,b,Int.toNat_of_nonneg (Int.emod_nonneg t (by decide : (36:Int)≠0)),
    Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (36:Int)≠0)),
    show (x%36-23*(t%36))%36=(x-23*t)%36 by omega] using e

private theorem anchor (t b : Int) (phase : (b-5*t)%18=15) :
    ∃ p : Int,b-4≤p ∧ p+2≤b ∧ Reset (fun x=>reference (t,x)) p 1 := by
  have residues : (b-23*t)%36=15 ∨ (b-23*t)%36=33 := by omega
  rcases residues with h|h
  · refine ⟨b-2,by omega,by omega,?_,?_,?_⟩
    · dsimp only
      rw [traveling,show (b-2-23*t)%36=13 by omega]; decide
    · dsimp only
      rw [traveling,show (b-2+(1:Nat)+1-23*t)%36=15 by omega]; decide
    · intro j small
      dsimp only
      rw [traveling,show (b-2+(j:Int)+1-23*t)%36=14 by omega]; decide
  · refine ⟨b-3,by omega,by omega,?_,?_,?_⟩
    · dsimp only
      rw [traveling,show (b-3-23*t)%36=30 by omega]; decide
    · dsimp only
      rw [traveling,show (b-3+(1:Nat)+1-23*t)%36=32 by omega]; decide
    · intro j small
      dsimp only
      rw [traveling,show (b-3+(j:Int)+1-23*t)%36=31 by omega]; decide

private theorem populated (t b : Int) : ∃ x : Int,b≤x ∧ x≤b+3 ∧ reference (t,x)=true := by
  have finite : ∀ s : Fin 36,∃ j : Fin 4,
      RayEther.field 0 (((s.val:Int)+(j.val:Int))%36)=true := by decide +kernel
  obtain ⟨j,on⟩:=finite ⟨((b-23*t)%36).toNat,by omega⟩
  refine ⟨b+(j.val:Int),by omega,by have := j.isLt; omega,?_⟩
  rw [traveling]
  dsimp only at on
  convert on using 2
  omega

private theorem cone_core (u v : Nat→Int→Bool) (K : Nat) (l : Int) (b : Nat→Int)
    (du : ∀ j<K,∀ x,step (u (j+1)) x=u j x)
    (dv : ∀ j<K,∀ x,step (v (j+1)) x=v j x)
    (anchors : ∀ j<K,∃ p : Int,b (j+1)<p ∧ p+2≤b j ∧ Reset (v j) p 1)
    (row : ∀ x,l≤x → x≤b 0 → u 0 x=v 0 x) :
    ∀ x,l-(K:Int)≤x → x≤b K → u K x=v K x := by
  have each (n : Nat) (le : n≤K) : ∀ x,l-(n:Int)≤x → x≤b n → u n x=v n x := by
    induction n with
    | zero => simpa using row
    | succ n ih =>
      intro x low high
      have lt : n<K := by omega
      obtain ⟨p,west,east,m⟩:=anchors n lt
      have word : Reset (step (v (n+1))) p 1 := by simpa only [funext (dv n lt)] using m
      exact (MultiReset.pinned (v (n+1)) (u (n+1)) x p (by omega)
        (fun y lower bound=>by rw [du n lt,dv n lt]; exact (ih (by omega) y (by omega) (by omega)).symm)
        word).symm
  exact each K le_rfl

/-- A chain of output resets determines the ancestors between its moving
right boundary and the fastest possible western characteristic. The clock,
reference history, and motion of the right boundary are unrestricted. -/
theorem reset_cone (u : Nat→Int→Bool) (v : Int→Int→Bool)
    (du : ∀ t x,u (t+1) x=step (u t) x) (dv : ∀ t x,v (t+1) x=step (v t) x)
    (T : Nat) (A l : Int) (b : Nat→Int)
    (anchors : ∀ k<T,∃ p : Int,b (k+1)<p ∧ p+2≤b k ∧ Reset (v (A-k)) p 1)
    (row : ∀ x,l≤x → x≤b 0 → u T x=v A x) (k : Nat) (age : k≤T) :
    ∀ x,l-(k:Int)≤x → x≤b k → u (T-k) x=v (A-k) x := by
  apply cone_core (fun j=>u (T-j)) (fun j=>v (A-j)) k l b
  · intro j small x
    rw [←du,show T-(j+1)+1=T-j by omega]
  · intro j small x
    rw [←dv,show A-((j+1:Nat):Int)+1=A-(j:Int) by omega]
  · exact fun j small=>anchors j (lt_of_lt_of_le small age)
  · simpa using row

/-- Version for two finite-age histories. Only the K traversed layers need
a reset, and neither trajectory is extended to negative time. -/
theorem reset_cone_two (u v : Nat→Int→Bool)
    (du : ∀ s x,u (s+1) x=step (u s) x) (dv : ∀ s x,v (s+1) x=step (v s) x)
    (T A K : Nat) (l : Int) (b : Nat→Int) (oldU : K≤T) (oldV : K≤A)
    (anchors : ∀ j<K,∃ p : Int,b (j+1)<p ∧ p+2≤b j ∧ Reset (v (A-j)) p 1)
    (row : ∀ x,l≤x → x≤b 0 → u T x=v A x) :
    ∀ x,l-(K:Int)≤x → x≤b K → u (T-K) x=v (A-K) x := by
  apply cone_core (fun j=>u (T-j)) (fun j=>v (A-j)) K l b
  · intro j small x
    rw [←du,show T-(j+1)+1=T-j by omega]
  · intro j small x
    rw [←dv,show A-(j+1)+1=A-j by omega]
  · exact anchors
  · simpa using row

/-- In the 36-ether the right endpoint can retreat five sites each tick. -/
theorem retreat (u : Nat→Int→Bool) (law : ∀ s x,u (s+1) x=step (u s) x)
    (T : Nat) (A l b : Int) (phase : (b-5*A)%18=15)
    (row : ∀ x,l≤x → x≤b → u T x=reference (A,x))
    (k : Nat) (age : k≤T) : ∀ x,l-(k:Int)≤x → x≤b-5*(k:Int) →
      u (T-k) x=reference (A-k,x) := by
  apply reset_cone u (fun t x=>reference (t,x)) law EtherFork.dynamics T A l
    (fun n=>b-5*(n:Int)) _ (by simpa using row) k age
  intro n _
  obtain ⟨p,lo,hi,marker⟩:=anchor (A-n) (b-5*(n:Int)) (by omega)
  exact ⟨p,by omega,hi,marker⟩

-- Center and masked neighbor, rather than two full columns, suffice.
private theorem readback (u : Nat→Int→Bool) (law : ∀ s x,u (s+1) x=step (u s) x)
    (T H : Nat) (A : Int)
    (cent : ∀ s≤H,u (T+s) 0=reference (A+s,0))
    (mask : ∀ s<H,(u (T+s) 0||u (T+s) 1)=
      (reference (A+s,0)||reference (A+s,1))) :
    ∀ x : Int,-(H:Int)≤x → x≤0 → u T x=reference (A,x) := by
  have back (t : Nat) (x : Int) : u t (x-1)=xor (u (t+1) x) (u t x||u t (x+1)) := by
    rw [law]; exact Rule30Realization.rule_left _ _ _
  have recover (t x : Int) :
      reference (t,x-1)=xor (reference (t+1,x)) (reference (t,x)||reference (t,x+1)) := by
    rw [EtherFork.dynamics]
    exact Rule30Realization.rule_left _ _ _
  have sub (d s : Nat) (room : d+s≤H) :
      u (T+s) (-(d:Int))=reference (A+s,-(d:Int)) ∧
      (d+s<H → (u (T+s) (-(d:Int))||u (T+s) (-(d:Int)+1))=
        (reference (A+s,-(d:Int))||reference (A+s,-(d:Int)+1))) := by
    induction d generalizing s with
    | zero => simpa using And.intro (cent s (by omega)) (mask s)
    | succ d ih =>
      have z := (ih s (by omega)).2 (by omega)
      have one := (ih (s+1) (by omega)).1
      have old := (ih s (by omega)).1
      rw [show T+(s+1)=T+s+1 by omega,show A+((s+1:Nat):Int)=A+(s:Int)+1 by omega] at one
      have left : u (T+s) (-((d+1:Nat):Int))=reference (A+s,-((d+1:Nat):Int)) := by
        rw [show -((d+1:Nat):Int)= -(d:Int)-1 by omega,back,recover,one,z]
      exact ⟨left,fun _=>by rw [left,show -((d+1:Nat):Int)+1= -(d:Int) by omega,old]⟩
  intro x lo hi
  have r:=(sub (-x).toNat 0 (by omega)).1
  simpa only [Nat.add_zero,Int.ofNat_zero,Int.add_zero,show -((-x).toNat:Int)=x by omega] using r

/-- From two observed histories, at least n specific black ancestors exist
k ticks earlier. One lies in each of n disjoint four-site blocks. -/
theorem budget (u : Nat→Int→Bool) (law : ∀ s x,u (s+1) x=step (u s) x)
    (T H k n : Nat) (A : Int) (age : k≤T) (width : 4*n+4*k+17≤H)
    (cent : ∀ s≤H,u (T+s) 0=reference (A+s,0))
    (mask : ∀ s<H,(u (T+s) 0||u (T+s) 1)=(reference (A+s,0)||reference (A+s,1))) :
    ∃ f : Fin n ↪ Int, ∀ i,-(H:Int)-k+4*(i.val:Int)≤f i ∧
      f i≤ -(H:Int)-k+4*(i.val:Int)+3 ∧ u (T-k) (f i)=true := by
  let b:Int:= -((-(5*A+15))%18)
  have bl : -17≤b := by dsimp [b]; omega
  have bh : b≤0 := by dsimp [b]; omega
  have old:=retreat u law T A (-(H:Int)) b (by dsimp [b]; omega)
    (fun x a z=>readback u law T H A cent mask x a (z.trans bh)) k age
  let left_ (i : Fin n) := -(H:Int)-k+4*(i.val:Int)
  choose f lo hi hit using fun i:Fin n=>populated (A-k) (left_ i)
  have inj : Function.Injective f := by
    intro i j same
    have a:=lo i; have b':=lo j; have c:=hi i; have d:=hi j
    dsimp only [left_] at a b' c d
    apply Fin.ext
    omega
  refine ⟨⟨f,inj⟩,fun i=>⟨lo i,hi i,?_⟩⟩
  have a:=lo i; have b':=hi i; have size:=i.isLt
  dsimp only [left_] at a b'
  change u (T-k) (f i)=true
  exact (old _ (by omega) (by omega)).trans (hit i)

/-- At every singleton age, in every ether phase, the center through H and
its OR reading through H-1 cannot both shadow the reference. This holds at
a horizon H=4 floor(T/6)+20, including before the western edge would be
visible by direct left reconstruction when T is large. -/
theorem exclusion (T : Nat) (A : Int) :
    let H:=4*(T/6)+20
    (∃ s≤H,cell (T+s) 0≠reference (A+s,0)) ∨
      ∃ s<H,(cell (T+s) 0||cell (T+s) 1)≠(reference (A+s,0)||reference (A+s,1)) := by
  let k:=T/6
  let H:=4*k+20
  let b: Int := -((-(5*A+15))%18)
  change (∃ s≤H,cell (T+s) 0≠reference (A+s,0)) ∨ ∃ s<H,(cell (T+s) 0||cell (T+s) 1)≠(reference (A+s,0)||reference (A+s,1))
  by_contra! same
  have cent : ∀ s≤H,cell (T+s) 0=reference (A+s,0) := same.1
  have mask : ∀ s<H,(cell (T+s) 0||cell (T+s) 1)=(reference (A+s,0)||reference (A+s,1)) := same.2
  have phase : (b-5*A)%18=15 := by dsimp [b]; omega
  have bl : -17≤b := by dsimp [b]; omega
  have bh : b≤0 := by dsimp [b]; omega
  have old:=retreat cell (fun _ _=>rfl) T A (-(H:Int)) b phase
    (fun x a z=>readback cell (fun _ _=>rfl) T H A cent mask x a (z.trans bh)) k (by dsimp [k]; omega)
  obtain ⟨x,lo,hi,on⟩:=populated (A-k) (-(H:Int)-(k:Int))
  have actual := old x lo (by dsimp [H] at *; omega)
  rw [←actual] at on
  have off : x < -((T-k:Nat):Int) := by dsimp [H,k] at *; omega
  rw [cell_eq_false_of_lt _ _ off] at on
  contradiction

end Rule30Submission.EtherAge
