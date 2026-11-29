import R032

namespace Rule30Submission.RayEther
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

-- Each entry encodes all three time phases on a left-moving diagonal.
private def table : List Nat :=
  [0,3,3,6,2,5,6,1,4,1,7,3,0,6,6,5,4,3,5,2,1,2,7,6,0,5,5,3,1,6,3,4,2,4,7,5]

private def bit (n a : Nat) := (table.getD n 0).testBit a

def field (t : Nat) (x : Int) : Bool := bit ((-(x+(t:Int)))%36).toNat (t%3)

private theorem tile : ∀ n : Fin 36, ∀ a : Fin 3,
    bit ((n.val+35)%36) ((a.val+1)%3)=
      rule (bit ((n.val+1)%36) a.val) (bit n.val a.val) (bit ((n.val+35)%36) a.val) := by
  decide +kernel

theorem update (t : Nat) (x : Int) :
    field (t+1) x=rule (field t (x-1)) (field t x) (field t (x+1)) := by
  let n:=((-(x+(t:Int)))%36).toNat
  let a:=t%3
  have checked:=tile ⟨n,by dsimp [n]; omega⟩ ⟨a,by dsimp [a]; omega⟩
  have left : ((-(x-1+(t:Int)))%36).toNat=(n+1)%36 := by dsimp [n]; omega
  have right : ((-(x+1+(t:Int)))%36).toNat=(n+35)%36 := by dsimp [n]; omega
  have next : ((-(x+((t+1:Nat):Int)))%36).toNat=(n+35)%36 := by dsimp [n]; omega
  simpa only [field,left,right,next,show (t+1)%3=(a+1)%3 by dsimp [a]; omega] using checked

theorem history (t : Nat) (x : Int) : evol (field 0) t x=field t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [evol,ih,ih,ih,update]

theorem spatial (t : Nat) (x : Int) : field t (x+36)=field t x := by
  unfold field
  rw [show (-(x+36+(t:Int)))%36=(-(x+(t:Int)))%36 by omega]

theorem temporal (t : Nat) (x : Int) : field (t+36) x=field t x := by
  unfold field
  rw [show (-(x+((t+36:Nat):Int)))%36=(-(x+(t:Int)))%36 by omega,
    show (t+36)%3=t%3 by omega]

/-- A gate on this left-moving diagonal is open at every tick. -/
theorem white (t : Nat) (x : Int) (h : (x+(t:Int))%36=0) : field t x=false := by
  unfold field
  rw [show (-(x+(t:Int)))%36=0 by omega]
  simp [bit,table]

/-- The tenth diagonal is black on all three phases. -/
theorem black (t : Nat) : ∃ r : Nat,0<r ∧ r≤36 ∧ field t (r:Int)=true := by
  let r:=(61-t%36)%36+1
  refine ⟨r,by dsimp [r]; omega,by dsimp [r]; omega,?_⟩
  unfold field
  rw [show (-((r:Int)+(t:Int)))%36=10 by dsimp [r]; omega]
  exact (by decide : ∀ a : Fin 3,bit 10 a.val=true) ⟨t%3,by omega⟩

theorem nonconstant : field 0 0≠field 2 0 := by decide +kernel

private theorem primitive : ∀ p : Fin 36,(∀ a : Fin 36,
    field ((a.val+p.val)%36) 0=field a.val 0) → p.val=0 := by decide +kernel

/-- A positive center period must consequently be a multiple of 36. -/
theorem exact_period (p : Nat) (clock : ∀ t, field (t+p) 0=field t 0) : 36∣p := by
  have normal (t : Nat) : field (t%36) 0=field t 0 :=
    Function.Periodic.map_mod_nat (f:=fun t=>field t 0) (fun t=>temporal t 0) t
  apply Nat.dvd_of_mod_eq_zero
  apply primitive ⟨p%36,by omega⟩
  intro a
  rw [Nat.add_mod_mod,normal,clock]

end Rule30Submission.RayEther
