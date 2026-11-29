import PhaseTriangle
import MeasureBound

namespace Rule30Submission.Admitted
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Rule30Submission

def length (h : Nat) := 3*h+2
def alphabet (h : Nat) := 2^(length h)
abbrev Blocks (h k : Nat) := Fin k → Fin (alphabet h)

private def markBits (h : Nat) :=
  (List.range (length h)).map (fun r => decide (r%2=0))

def marker (h : Nat) : Fin (alphabet h) :=
  let v:=BitVec.ofBoolListLE (markBits h)
  ⟨v.toNat,by simpa [alphabet,v,markBits] using v.isLt⟩

private theorem marker_bit (h r : Nat) (hr : r<length h) :
    (marker h).val.testBit r=decide (r%2=0) := by
  change (BitVec.ofBoolListLE (markBits h)).toNat.testBit r=_
  simp [BitVec.testBit_toNat,markBits,List.getD_eq_getElem?_getD,List.getElem?_range hr]

/-- Flatten the k consecutive eastern blocks, least significant bit first. -/
def suffix {h k : Nat} (w : Blocks h k) (j : Nat) : Bool :=
  if fits : j/(length h)<k then (w ⟨j/(length h),fits⟩).val.testBit (j%(length h)) else false

private theorem in_block {h k : Nat} (w : Blocks h k) (i : Fin k) (r : Nat) (hr : r<length h) :
    suffix w (i.val*length h+r)=(w i).val.testBit r := by
  have pos : 0<length h := by simp [length]
  rw [show i.val*length h+r=r+length h*i.val by rw [Nat.mul_comm i.val,Nat.add_comm]]
  simp [suffix,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr,i.isLt]

/-- One genuine initial configuration realizes the prescribed h center
    readings and the entire final eastern word: h leading bits followed
    by k blocks at coordinates h+1 through h+k*(3h+2). -/
def ok (h k : Nat) (c p : Fin h→Bool) (w : Blocks h k) : Prop :=
  ∃ f : Int→Bool, (∀ t : Fin h,evol f t.val 0=c t) ∧
    (∀ i : Fin h,evol f h ((i.val+1:Nat):Int)=p i) ∧
    ∀ j<k*length h,evol f h ((h+j+1:Nat):Int)=suffix w j

/-- Conditioning on any marked suffix permits at most one leading word. -/
theorem unique (h k : Nat) (c : Fin h→Bool) (w : Blocks h k)
    (hit : ∃ i,w i=marker h) (p q : Fin h→Bool) (hp : ok h k c p w) (hq : ok h k c q w) :
    p=q := by
  obtain ⟨i,occ⟩:=hit
  obtain ⟨f,fc,fp,fw⟩:=hp
  obtain ⟨g,gc,gp,gw⟩:=hq
  let base:=i.val*length h
  have limit : base+length h≤k*length h := by
    simpa only [base,Nat.succ_mul] using Nat.mul_le_mul_right (length h) (show i.val+1≤k by omega)
  let a : Int := (h:Int)+base+1
  let b : Int := a+length h-1
  have L : length h=3*h+2 := rfl
  have agree (x : Int) (lo : (h:Int)+1≤x) (hi : x≤b) : evol f h x=evol g h x := by
    let j:=(x-h-1).toNat
    have room : j<k*length h := by dsimp [j,b,a] at *; omega
    have eq : ((h+j+1:Nat):Int)=x := by dsimp [j]; omega
    exact eq ▸ (fw j room).trans (gw j room).symm
  have anchored (x : Int) (lo : a+1≤x) (hi : x≤b) : evol f h x=MultiReset.checker (-a) x := by
    let r := (x-a).toNat
    have room : r<length h := by dsimp [r,b] at *; omega
    have co : ((h+(base+r)+1:Nat):Int)=x := by dsimp [r,a] at *; omega
    have at_:=fw (base+r) (by omega)
    rw [in_block w i r room,occ,marker_bit h r room,co] at at_
    rw [at_]
    unfold MultiReset.checker
    congr 1
    have cast : (r:Int)=x+ -a := by dsimp only [r]; omega
    rw [←cast]
    norm_cast
  have eq:=PhaseTriangle.separate f g h (a+1) b (-a) (by dsimp [a]; omega)
    (by dsimp [b]; omega) (fun t ht=>(fc ⟨t,ht⟩).trans (gc ⟨t,ht⟩).symm) agree anchored
  funext t
  exact (fp t).symm.trans ((eq t).trans (gp t))

/-- Every suffix has a compatible prefix, including when h or k is zero. -/
theorem some_prefix (h k : Nat) (c : Fin h→Bool) (w : Blocks h k) :
    ∃ p,ok h k c p w := by
  let center (t : Nat) := if early : t<h then c ⟨t,early⟩ else false
  obtain ⟨f,_,bits,tail⟩:=MeasureBound.realize_suffix h (k*length h) center (suffix w)
  exact ⟨fun i=>evol f h ((i.val+1:Nat):Int),f,
    fun i=>by simpa only [center,dite_eq_left i.isLt] using bits i.val i.isLt,fun _=>rfl,tail⟩

/-- Counts of actual terminal words for any fixed h-tick center history. -/
theorem capacity (h k : Nat) (c : Fin h→Bool) :
    (alphabet h)^k≤MeasureBound.count (ok h k c) ∧
    MeasureBound.count (ok h k c)≤(alphabet h)^k+(2^h-1)*(alphabet h-1)^k :=
  ⟨MeasureBound.lower h k _ _ (some_prefix h k c),
   MeasureBound.upper h k _ (marker h) _ (unique h k c)⟩

end Rule30Submission.Admitted
