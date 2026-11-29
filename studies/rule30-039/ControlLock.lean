import StripClock
import ClockRotate

namespace Rule30Submission.ControlLock

open StripClock

def unpack (a : Fin 256) : Strip.Row 5 := fun j=>a.val.testBit j.val

def pack (x : Strip.Row 5) : Fin 256 :=
  let b:=BitVec.ofBoolListLE (List.ofFn x)
  ⟨b.toNat,by simpa using b.isLt⟩

private theorem unpack_pack (x : Strip.Row 5) : unpack (pack x)=x := by
  funext j
  change (BitVec.ofBoolListLE (List.ofFn x)).toNat.testBit j.val = x j
  change (BitVec.ofBoolListLE (List.ofFn x)).getLsbD j.val=x j
  rw [BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp : j.val<(List.ofFn x).length), Option.getD_some, List.getElem_ofFn]

/-- Two free exterior bits and all eight Rule 30 updates in one packed byte. -/
def motion (a : Fin 256) (l r : Bool) : Fin 256 :=
  let num := ((a.val <<< 1) ||| l.toNat) ^^^ (a.val ||| (a.val >>> 1) ||| (r.toNat <<< 7))
  ⟨num%256,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4000 in
private theorem move : ∀a : Fin 256,∀ l r : Bool,pack (Strip.next (unpack a) l r)=motion a l r := by
  decide +kernel

def key (table : List Nat) (phase : Nat) (a : Fin 256) :=
  ((table.getD phase 0) >>> (8*a.val)) % 256

def output (patterns : List Nat) (id phase : Nat) := (patterns.getD (id%4) 0).testBit phase

/-- Along every legal infinite path the integer key decreases or stays fixed.
At a fixed key the mask depends only on the clock phase. -/
def Certificate (w : List Bool) (table patterns : List Nat) : Prop :=
  ∀ p : Fin w.length,∀ a : Fin 256, a.val.testBit 1=w[p.val] →
    ((a.val.testBit 1 || a.val.testBit 2)=output patterns (key table p.val a) p.val) ∧
    (∀ l r : Bool, let b:=motion a l r; let j:=(p.val+1)%w.length
      b.val.testBit 1=w.getD j false → key table j b≤key table p.val a)

instance (w : List Bool) (table patterns : List Nat) : Decidable (Certificate w table patterns) := by
  unfold Certificate;infer_instance

theorem sound (w : List Bool) (pos : 0<w.length) (table patterns : List Nat)
    (cert : Certificate w table patterns) : GraphLock.Lock (edge 5 w) (label 5 w) := by
  classical
  intro q legal
  let rows (t : Nat):=pack (q t).2
  let id (t : Nat):=key table (q t).1.val (rows t)
  have read (t : Nat) : unpack (rows t)=(q t).2 := unpack_pack _
  have agrees (t : Nat) : (rows t).val.testBit 1=w[(q t).1.val] := by
    have bit:=congrFun (read t) (⟨1,by decide⟩ : Fin 8)
    exact bit.trans (legal t).2.1
  have bound (t : Nat) : id (t+1) ≤ id t := by
    obtain ⟨phase,_,l,r,step⟩:=legal t
    have transit : motion (rows t) l r = rows (t+1) := by rw [←move,read,←step]
    have cut:= (cert (q t).1 (rows t) (agrees t)).2 l r
    dsimp only at cut
    rw [transit,←phase] at cut
    exact cut (by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (q (t+1)).1.isLt] using agrees (t+1))
  have min_exists : ∃ m,∃ t,id t=m := ⟨id 0,0,rfl⟩
  let m:=Nat.find min_exists
  obtain ⟨T,found⟩:= Nat.find_spec min_exists
  have steady (s : Nat) (late : T≤s) : id s=m := by
    have low:= Nat.find_min' min_exists (show ∃j,id j=id s from ⟨s,rfl⟩)
    have high:=antitone_nat_of_succ_le bound late
    omega
  have emits (s : Nat) : label 5 w (q s)=output patterns (id s) (q s).1.val := by
    have eq:=congrArg (Strip.mask 5) (read s)
    exact eq.symm.trans (cert (q s).1 (rows s) (agrees s)).1
  refine ⟨T,w.length,pos,fun s hs=>?_⟩
  have ph := ClockRotate.phase (Strip.letter 5) w (fun t=>q (s+t)) w.length (fun j _=>legal (s+j)) w.length le_rfl
  simp only [Nat.add_zero,Nat.add_mod_right,Nat.mod_eq_of_lt (q s).1.isLt] at ph
  change label 5 w (q (s+w.length))=label 5 w (q s)
  rw [emits,emits,steady _ (by omega),steady s hs,ph]

end Rule30Submission.ControlLock
