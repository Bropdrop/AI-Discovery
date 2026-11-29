import R033
import EasternRay
import Mathlib.Data.Fintype.BigOperators

namespace Rule30Submission.PrefixGates
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev Word (n : Nat) := Fin n→Bool

def eastWord (x : Int→Bool) (n : Nat) : Word n := fun j=>x ((j.val:Int)+1)

def fill {n : Nat} (w : Word n) (z : Int) := if h : 1≤z ∧ z≤(n:Int) then
  w ⟨(z-1).toNat,by omega⟩ else false

private theorem launch {n : Nat} (w : Word n) (j : Fin n) : fill w ((j.val:Int)+1)=w j := by
  simp [fill,show ((j.val:Int)+1≤(n:Int)) by omega]

/-- Odd sites of the initial word are free coordinates. The other coordinates
are the first k samples on the incoming diagonal, starting at eastern site 2k. -/
def bits (k : Nat) (w : Word (2*k)) (j : Fin k) := w ⟨2*j.val,by omega⟩
def gates (k : Nat) (w : Word (2*k)) (t : Fin k) := evol (fill w) t.val ((2*k:Nat)- (t.val:Int))

/-- The paired coordinates are a lossless parametrization of all eastern
words. Each time sample is tied to a different even initial site by the
left-permutive characteristic. The proof uses no distribution on words. -/
theorem coordinates (k : Nat) : Function.Bijective (fun w : Word (2*k)=>(bits k w,gates k w)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro u v both
    by_contra bad
    have split_ : ∃ z,fill u z≠fill v z := by
      by_contra! same
      exact bad (funext fun j=>(launch _ j).symm.trans ((same _).trans (launch _ j)))
    obtain ⟨q,le,obs⟩:=SeedInvariant.last_difference (fill u) (fill v) (2*k:Nat)
      (fun z large=>by simp only [fill,dite_eq_right (show ¬(1≤z ∧ z≤((2*k:Nat):Int)) by omega)]) split_
    have diff : fill u q≠fill v q := by simpa only [Nat.cast_zero,Int.add_zero,evol] using (obs 0).1
    have pos : 0<q := by
      by_contra! no
      simp only [fill,dite_eq_right (show ¬(1≤q ∧ q≤((2*k:Nat):Int)) by omega),ne_self_iff_false] at diff
    let j:=q.toNat
    have cast : (j:Int)=q:=Int.toNat_of_nonneg (by omega)
    have cap:j≤2*k:=by omega
    by_cases odd : j%2=1
    · let i : Fin k := ⟨j/2,by omega⟩
      let z : Fin (2*k):=⟨2*i.val,by omega⟩
      have read_ := congrFun (congrArg Prod.fst both) i
      have close : (z.val:Int)+1=q := by dsimp [z,i]; omega
      apply diff
      rw [←close,launch,launch];exact read_
    · let t : Fin k:=⟨k-j/2,by omega⟩
      have same:=congrFun (congrArg Prod.snd both) t
      have place : q+(t.val:Int)=((2*k:Nat):Int)-t.val := by dsimp [t];omega
      exact (obs t.val).1 (by simpa only [gates,place] using same)
  · classical
    simp [Word,show 2*k=k+k by omega,Nat.pow_add]

/-- Every prescribed pattern of the first k gates has exactly 2^k possible
length-2k prefixes. This counts the gates themselves, not observable differences. -/
theorem fiber (k : Nat) (z : Word k) : Nat.card { w : Word (2*k) // gates k w=z }=2^k := by
  let free (x : { w : Word (2*k) // gates k w=z }) := bits k x.val
  have bij:=coordinates k
  have both : Function.Bijective free := by
    constructor
    · intro x y same
      exact Subtype.ext (bij.1 (Prod.ext same (x.property.trans y.property.symm)))
    · intro target
      obtain ⟨u,e⟩:=bij.2 (target,z)
      exact ⟨⟨u,congrArg Prod.snd e⟩,congrArg Prod.fst e⟩
  rw [Nat.card_eq_of_bijective _ both];simp

/-- The sampled part of the diagonal uses exactly the recorded eastern
interval and is identical to the physical evolution there. -/
theorem physical (k : Nat) (x : Int→Bool) (t : Fin k) :
    gates k (eastWord x (2*k)) t=evol x t.val (((2*k:Nat):Int)-t.val) := by
  apply CounterLift.light
  intro z lo hi
  let i : Fin (2*k) := ⟨(z-1).toNat,by omega⟩
  have addr : (i.val:Int)+1=z := by dsimp [i];omega
  have got:=launch (eastWord x (2*k)) i
  simpa only [eastWord,addr] using got

/-- A real synchronous first discrepancy on both sides can use only one
of the 2^k words counted by the all-white gate fiber theorem. -/
theorem viable (k : Nat) (x y : Int→Bool)
    (west : Timing.westAt x y 0 0 (2*k+1))
    (east : EasternFront.First (EasternRay.half x 0) (EasternRay.half y 0) 0 (2*k+1))
    (clock : ∀ s≤2*k+1,evol x s 0=evol y s 0) :
    gates k (eastWord x (2*k))=fun _=>false := by
  have opened:=(EasternRay.balanced x y 0 (2*k) west east (fun s hs=>clock s (by omega))).mp
    (clock (2*k+1) le_rfl)
  funext t
  rw [physical]
  simpa only [Int.zero_add, Nat.cast_sub (show t.val≤2*k by omega)] using opened t.val (by omega)

/-- Reading five original cells from east to west, the third gate test
already imposes a multiplicative identity on alternating coordinates. -/
theorem first_three (a b c d e : Bool) : (a=false ∧ rule c b a=false ∧
    rule (rule e d c) (rule d c b) (rule c b a)=false) ↔
    (a=false ∧ c=b ∧ e=(d && b)) := by revert a b c d e;decide

/-- The linear Rule 150 control can have all three gate sites white while
violating Rule 30's multiplicative identity at the fifth original cell. -/
theorem rule150_control : let f:=fun a b c : Bool=>xor a (xor b c)
    f true true false=false ∧
    f (f true false true) (f false true true) (f true true false)=false ∧
    rule (rule true false true) (rule false true true) (rule true true false)=true := by decide

end Rule30Submission.PrefixGates
