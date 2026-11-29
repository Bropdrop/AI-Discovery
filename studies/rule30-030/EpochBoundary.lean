import Epoch
import ActiveControl

namespace Rule30Submission.EpochBoundary
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory

def Film (u : Nat→Field) := ∀ t x, u (t+1) x=rule (u t (x-1)) (u t x) (u t (x+1))
def Same (u v : Nat→Field) (C N : Nat) :=
  ∀ n≤N, ∀ x : Int, -(n:Int)<x → x<n → u (C-n) x=v (C-n) x

def E (u v : Nat→Field) (C n : Nat) := xor (u (C-n) n) (v (C-n) n)
def W (u v : Nat→Field) (C n : Nat) := xor (u (C-n) (-(n:Int))) (v (C-n) (-(n:Int)))
def gate (u : Nat→Field) (C n : Nat) := !(u (C-n) ((n:Int)-1))

-- Starting at radius p, multiply all gates at radii p+1 through p+n.
def pass (u : Nat→Field) (C p : Nat) : Nat→Bool
  | 0 => true
  | n+1 => pass u C p n && gate u C (p+n+1)

theorem step {u v : Nat→Field} (fu : Film u) (fv : Film v) (C N p : Nat)
    (room : N≤C) (ht : p+1≤N) (hp : 0<p) (same : Same u v C N) :
    W u v C (p+1)=W u v C p ∧ E u v C p=(gate u C (p+1) && E u v C (p+1)) := by
  have time : C-p=C-(p+1)+1 := by omega
  have a:=fu (C-(p+1)) (-(p:Int)); have b:=fv (C-(p+1)) (-(p:Int))
  have c:=fu (C-(p+1)) (p:Int); have d:=fv (C-(p+1)) (p:Int)
  have h₁:=same (p+1) ht (-(p:Int)) (by omega) (by omega)
  have h₂:=same (p+1) ht (-(p:Int)+1) (by omega) (by omega)
  have h₃:=same (p+1) ht ((p:Int)-1) (by omega) (by omega)
  have h₄:=same (p+1) ht p (by omega) (by omega)
  simp only [rule,h₁,h₂,h₃,h₄] at a b c d
  constructor
  · simp only [W,time,a,b,Nat.cast_add_one,show -((p:Int)+1)= -(p:Int)-1 by ring]
    exact (by decide : ∀ a b h : Bool, xor a b=xor (xor a h) (xor b h)) _ _ _
  · simp only [E,gate,time,c,d,Nat.cast_add_one,add_sub_cancel_right,h₄]
    exact (by decide : ∀ a b c d : Bool, xor (xor a (b || c)) (xor a (b || d))=
        (!b && xor c d)) _ _ _ _

private theorem first {u v : Nat→Field} (fu : Film u) (fv : Film v) (C N : Nat)
    (room : N≤C) (pos : 0<N) (same : Same u v C N) (tip : u C 0=v C 0) :
    W u v C 1=(gate u C 1 && E u v C 1) := by
  have a:=fu (C-1) 0; have b:=fv (C-1) 0
  rw [show C-1+1=C by omega,tip] at a
  rw [show C-1+1=C by omega] at b
  rw [b] at a
  have hi:=same 1 (by omega) 0 (by decide) (by decide)
  simp only [zero_sub,zero_add,rule,hi] at a
  simp only [W,E,gate,Nat.cast_one,sub_self,hi]
  exact (by decide : ∀ a b c d e : Bool, xor b (c || e)=xor a (c || d) →
        xor a b=(!c && xor d e)) _ _ _ _ _ a

theorem west_const {u v : Nat→Field} (fu : Film u) (fv : Film v) (C N p : Nat)
    (room : N≤C) (ht : p+1≤N) (same : Same u v C N) : W u v C (p+1)=W u v C 1 := by
  induction p with
  | zero => rfl
  | succ p ih => exact ((step fu fv C N (p+1) room ht (by omega) same).1).trans (ih (by omega))

theorem east_product {u v : Nat→Field} (fu : Film u) (fv : Film v) (C N p n : Nat)
    (room : N≤C) (ht : p+n≤N) (hp : 0<p) (same : Same u v C N) :
    E u v C p=(pass u C p n && E u v C (p+n)) := by
  induction n with
  | zero => simp [pass]
  | succ n ih =>
    rw [ih (by omega),(step fu fv C N (p+n) room (by omega) (by omega) same).2,pass,
      Nat.add_succ,Bool.and_assoc]; rfl

/-- A co-terminal mirror-pair discrepancy has just one free outer bit once
    the strict interior and terminal center agree. The eastern gates are all
    read in that common strict interior. -/
theorem one_bit {u v : Nat→Field} (fu : Film u) (fv : Film v) (C N p : Nat)
    (room : N≤C) (ht : p≤N) (hp : 0<p) (same : Same u v C N) (tip : u C 0=v C 0) :
    xor (W u v C p) (E u v C p) =
      (xor (gate u C 1 && pass u C 1 (N-1)) (pass u C p (N-p)) && E u v C N) := by
  obtain ⟨p,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  rw [west_const fu fv C N p room ht same,first fu fv C N room (by omega) same tip,
      east_product fu fv C N 1 (N-1) room (by omega) (by decide) same,
      east_product fu fv C N (p+1) (N-(p+1)) room (by omega) (by omega) same,
      show 1+(N-1)=N by omega,show p+1+(N-(p+1))=N by omega]
  exact (by decide : ∀ a b c d : Bool, xor (a && (b && d)) (c && d)=
    (xor (a && b) c && d)) _ _ _ _

def productAt (u : Nat→Field) (t : Nat) (x : Int) := u t x && u t (x+1)

def Hot (u v : Nat→Field) (C N r : Nat) (x : Int) : Prop :=
  0<r ∧ r≤N ∧ -(r:Int)<x ∧ x<r ∧ productAt u (C-r) x≠productAt v (C-r) x

private theorem location {u v : Nat→Field} {C N r : Nat} {x : Int} (s : Same u v C N)
    (h : Hot u v C N r x) : x=(r:Int)-1 ∧ gate u C r=false ∧ E u v C r=true := by
  obtain ⟨_,hr,lo,hi,lit⟩:=h
  have left:=s r hr x lo hi
  unfold productAt at lit
  by_cases hx : x=(r:Int)-1
  · refine ⟨hx,?_⟩
    subst x
    rw [sub_add_cancel] at lit
    unfold gate E
    cases a : u (C-r) ((r:Int)-1) <;> cases b : u (C-r) r <;> cases c : v (C-r) r <;> simp_all
  · have right:=s r hr (x+1) (by omega) (by omega)
    exact False.elim (lit (by rw [left,right]))

/-- Agreement of strict cell interiors permits at most one genuine bond
    discrepancy in the entire backward cone. No terminal-center agreement is
    required. An open east gate keeps the discrepancy alive without firing
    this bond; the first closed gate can fire it but then kills it. -/
theorem unique_source {u v : Nat→Field} (fu : Film u) (fv : Film v) {C N r a : Nat}
    {x y : Int} (room : N≤C) (same : Same u v C N)
    (one : Hot u v C N r x) (two : Hot u v C N a y) : r=a ∧ x=y := by
  obtain ⟨hx,g₁,e₁⟩:=location same one
  obtain ⟨hy,g₂,e₂⟩:=location same two
  have noPair (i j : Nat) (p : 0 < i) (l : i < j) (b : j≤N)
      (lit : E u v C i=true) (shut : gate u C j=false) : False := by
    have atGate := (step fu fv C N (j-1) room (by omega) (by omega) same).2
    rw [show j-1+1=j by omega,shut,Bool.false_and] at atGate
    have spread:=east_product fu fv C N i (j-1-i) room (by omega) p same
    rw [show i+(j-1-i)=j-1 by omega,atGate,Bool.and_false,lit] at spread
    contradiction
  have eqn : r=a := by
    rcases lt_trichotomy r a with h|h|h
    · exact False.elim (noPair r a one.1 h two.2.1 e₁ g₂)
    · exact h
    · exact False.elim (noPair a r two.1 h one.2.1 e₂ g₁)
  exact ⟨eqn,by omega⟩

end Rule30Submission.EpochBoundary
