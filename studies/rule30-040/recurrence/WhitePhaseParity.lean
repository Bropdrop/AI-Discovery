import CorrelatedWindows
import Ruliology.CellularAutomata.Rule30Prize

namespace Rule30Submission.WhitePhaseParity
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30Submission.CorrelatedWindows

private theorem black_phase (P T a : Nat) (hp : 0<P) (late : T≤a)
    (clock : ∀t,T≤t → cell (t+P) 0=cell t 0) :
    ∃b,a≤b ∧ b<a+P ∧ cell b 0=true := by
  by_contra! none
  apply no_column_eventually_constant 0
  refine ⟨a,false,fun t ht=>?_⟩
  let r:=(t-a)%P
  let q:=(t-a)/P
  have sm : r<P := Nat.mod_lt _ hp
  have eq : r+q*P=t-a := Nat.mod_add_div' _ _
  have per:=periodic_mul (f:=fun t=>cell t 0) (T:=T) (P:=P) clock q (a+r) (by omega)
  rw [show a+r+q*P=t by omega] at per
  exact per.trans (by simpa using none (a+r) (by omega) (by omega))

private theorem back (t : Nat) : cell t (-1) =
    xor (cell (t+1) 0) (cell t 0 || cell t 1) := cell_left t 0

private theorem onsets {s b : Nat} (d : Nat→Prop) (hb : ¬d b) (hs : d s) (order : b≤s) :
    ∃t,b≤t ∧ t<s ∧ ¬d t ∧ d (t+1) := by
  classical
  have ex : ∃k,b≤k ∧ d k := ⟨s,order,hs⟩
  let k:=Nat.find ex
  have spec : b≤k ∧ d k := Nat.find_spec ex
  have cap : k≤s := Nat.find_min' ex (And.intro order hs)
  have lt : b<k := by
    by_contra! same
    exact hb (by simpa only [show k=b by omega] using spec.2)
  refine ⟨k-1,by omega,by omega,?_,by simpa only [show k-1+1=k by omega] using spec.2⟩
  intro bad
  exact Nat.find_min ex (show k-1<k by omega) ⟨by omega,bad⟩

/-- For every hypothetical period, every onset and every positive sampling
length, a bounded pair of sliding windows has a white next center, unchanged
west-one parity, changed west-two parity and changed empty-eastern-word
parity. Thus one of the windows has even western depth-two parity on the
required white phase. Consecutive white center ticks are allowed. -/
theorem forced_even (P T a n : Nat) (positive : 0<P) (many : 0<n) (late : T≤a)
    (clock : ∀t,T≤t → cell (t+P) 0=cell t 0) :
    ∃ A, a≤A ∧ A<2*a+2*P+n*P ∧ cell (A+1) 0=false ∧
      block (fun t=>cell t (-1)) P A n=block (fun t=>cell t (-1)) P (A+P) n ∧
      block (fun t=>cell t (-2)) P A n≠block (fun t=>cell t (-2)) P (A+P) n ∧
      block emptyPair P A n≠block emptyPair P (A+P) n := by
  let L:=n*P
  have posL : 0<L := Nat.mul_pos many positive
  have per (t : Nat) (ht : a≤t) : cell (t+L) 0=cell t 0 :=
    periodic_mul (f:=fun t=>cell t 0) (T:=T) (P:=P) clock n t (by omega)
  obtain ⟨b,ab,cap,black⟩:=black_phase P T a positive late clock
  let D:=fun t : Nat => cell t (-1)≠cell (t+L) (-1)
  have off : ¬D b := by
    change ¬(cell b (-1)≠cell (b+L) (-1))
    rw [back b,back (b+L),show b+L+1=b+1+L by omega,per (b+1) (by omega),per b ab,black]
    simp
  obtain ⟨v,lo,hi,white,dis⟩:=Rule30MaskedJen.periodic_window (P:=L) (T:=a)
    posL per (b+L) (by omega)
  let s:=v-L
  have aligned : s+L=v := by dsimp [s];omega
  have lo_s : b≤s := by omega
  have on_ : D s := by
    change cell s (-1)≠cell (s+L) (-1)
    rw [back s,back (s+L),show s+L+1=s+1+L by omega,per (s+1) (by omega)]
    have earlier : cell s 0=false := (per s (by omega)).symm.trans (aligned ▸ white)
    rw [aligned,white,earlier]
    simpa only [Bool.false_or,ne_eq,Bool.xor_right_inj] using dis.symm
  obtain ⟨A,ba,small,old,new_⟩:=onsets D off on_ lo_s
  change ¬(cell A (-1)≠cell (A+L) (-1)) at old
  have m : cell A (-1)=cell (A+L) (-1) := not_not.mp old
  change cell (A+1) (-1)≠cell (A+1+L) (-1) at new_
  have eq₂ : cell ((A+1)+1+L) 0=cell ((A+1)+1) 0 := per _ (by omega)
  have east : cell (A+1) 0=false ∧ cell (A+1) 1≠cell (A+1+L) 1 := by
    rw [back (A+1),back (A+1+L),show A+1+L+1=A+1+1+L by omega,eq₂,
      per (A+1) (by omega)] at new_
    cases co : cell (A+1) 0 <;> simp_all
  have w : cell A (-2)≠cell (A+L) (-2) := by
    rw [show A+1+L=A+L+1 by omega] at new_
    change rule (cell A (-2)) (cell A (-1)) (cell A 0)≠
      rule (cell (A+L) (-2)) (cell (A+L) (-1)) (cell (A+L) 0) at new_
    rw [m,per A (by omega)] at new_
    exact fun eq=>new_ (by rw [eq])
  have pair_ : emptyPair A≠emptyPair (A+L) := by
    have bad:=east.2
    rw [show A+1+L=A+L+1 by omega] at bad
    change xor (cell A 0) (cell A 1 || cell A 2)≠
      xor (cell (A+L) 0) (cell (A+L) 1 || cell (A+L) 2) at bad
    rw [per A (by omega)] at bad
    intro e
    exact bad ((by decide : ∀ c d f : Bool,(!d)=(!f) → xor c d=xor c f) _ _ _ e)
  have transport (f : Nat→Bool) :
      (block f P A n=block f P (A+P) n) ↔ f A=f (A+L) :=
    (by decide : ∀a b c d : Bool,xor a b=xor c d → ((a=b) ↔ (c=d))) _ _ _ _ (slide f P A n)
  refine ⟨A,by omega,?_,east.1,(transport _).mpr m,fun eq=>w ((transport _).mp eq),
    fun eq=>pair_ ((transport _).mp eq)⟩
  change A<2*a+2*P+L
  omega

end Rule30Submission.WhitePhaseParity
