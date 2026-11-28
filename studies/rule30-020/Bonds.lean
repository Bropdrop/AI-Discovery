import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30Diagonals

namespace Rule30Submission.Bonds
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals

def bond (x : Int) (t : Nat) := cell t x && cell t (x+1)

theorem fall (x : Int) (t : Nat) :
    bond (x-1) t=(cell t x && !cell (t+1) x) := by
  simp only [bond,sub_add_cancel,cell]
  exact (by decide : ∀ a b c : Bool, (a && b)=(b && !rule a b c)) _ _ _

def decode (left center centerTwo nearFall nextNearFall farFall : Bool) :=
  if left then !nearFall else if center then !centerTwo else farFall || nextNearFall

-- x is the observed column; only its left neighbor is carried as state.
theorem reconstruct (x : Int) (t : Nat) :
    cell (t+1) (x-1)=decode (cell t (x-1)) (cell t x) (cell (t+2) x)
      (bond (x-2) t) (bond (x-2) (t+1)) (bond (x-3) t) := by
  rw [show x-3=(x-2)-1 by omega,fall,show x-2=(x-1)-1 by omega,fall,fall]
  simp only [cell,show x-1+1=x by omega,show x-1-1+1=x-1 by omega]
  generalize cell t (x-1-1-1)=a; generalize cell t (x-1-1)=b
  generalize cell t (x-1)=l; generalize cell t x=c
  generalize cell t (x+1)=r; generalize cell t (x+1-1)=s
  generalize cell t (x+1+1)=v
  revert a b l c r s v
  decide +kernel

-- Split the next western bond into a center-only drive and a masked right-neighbor correction.
def base (c d e : Bool) := ((!c && d && e) ^^ (c && !d && !e))
def masked (x : Int) (t : Nat) := !cell t x && cell t (x+1)

theorem next_bond (x : Int) (t : Nat) :
    bond (x-2) t =
      (base (cell t x) (cell (t+1) x) (cell (t+2) x) ^^
      ((cell (t+2) x && masked x t) ^^ (cell t x && masked x (t+1)))) := by
  rw [show x-2=(x-1)-1 by omega,fall]
  simp only [masked,cell,show x-1+1=x by omega,show x+1-1=x by omega]
  generalize cell t (x-1-1)=k; generalize cell t (x-1)=l
  generalize cell t x=c; generalize cell t (x+1)=r; generalize cell t (x+1+1)=s
  revert k l c r s
  decide +kernel

private theorem common_drive (x : Int) (T P : Nat) (positive : 0<P)
    (C : ∀ t≥T,cell (t+P) x=cell t x)
    (N : ∀ t≥T,bond (x-2) (t+P)=bond (x-2) t)
    (D : ∀ t≥T,bond (x-3) (t+P)=bond (x-3) t) :
    EventuallyPeriodic (fun t => cell t (x-1)) := by
  let F := fun (t : Nat) (l : Bool) => decode l (cell t x) (cell (t+2) x)
    (bond (x-2) t) (bond (x-2) (t+1)) (bond (x-3) t)
  have step (t : Nat) (_ : T≤t) : cell (t+1) (x-1)=F t (cell t (x-1)) := reconstruct x t
  have repeatF (t : Nat) (ht : T≤t) : F (t+P)=F t := by
    funext l
    simp only [F,show t+P+2=t+2+P by omega,show t+P+1=t+1+P by omega,
      C t ht,C (t+2) (by omega),N t ht,N (t+1) (by omega),D t ht]
  exact ⟨T+P,2*P,by omega,transducer_periodic (x:=fun t => cell t (x-1)) step repeatF⟩

theorem no_two_periodic_bonds (x : Int) (centerPer : EventuallyPeriodic (fun t => cell t x)) :
    ¬(EventuallyPeriodic (bond (x-2)) ∧ EventuallyPeriodic (bond (x-3))) := by
  rintro ⟨nearPer,farPer⟩
  obtain ⟨T,p,hp,c,n⟩ := common_period centerPer nearPer
  obtain ⟨S,q,hq,d⟩ := farPer
  apply jen x (x-1) (by omega) ⟨centerPer,?_⟩
  apply common_drive x (max T S) (q*p) (Nat.mul_pos hq hp)
  · exact fun t ht => periodic_mul (f:=fun t => cell t x) c q t (by omega)
  · exact fun t ht => periodic_mul n q t (by omega)
  · rw [Nat.mul_comm q p]
    exact fun t ht => periodic_mul d p t (by omega)

-- Two spatially periodic, bi-infinite control histories; bits increase eastward.
private def first : Fin 4 → Nat := ![2,7,73,126]
private def second : Fin 4 → Nat := ![112,25,111,32]
private def bit (rows : Fin 4 → Nat) (t : Fin 4) (x : Fin 7) := (rows t).testBit x.val
private def orbit (rows : Fin 4 → Nat) := ∀ t x,
  bit rows (t+1) x=rule (bit rows t (x-1)) (bit rows t x) (bit rows t (x+1))
private def q (rows : Fin 4 → Nat) (t : Fin 4) (x : Fin 7) :=
  bit rows t x && bit rows t (x+1)

theorem ambiguity : orbit first ∧ orbit second ∧
    (∀ t, bit first t 0=bit second t 0) ∧
    q first 0 5≠q second 0 5 ∧ q first 1 0≠q second 1 0 := by
  unfold orbit
  decide +kernel

end Rule30Submission.Bonds
