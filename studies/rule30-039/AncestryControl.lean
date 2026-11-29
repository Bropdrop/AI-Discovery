import BranchAncestry
import StripClock
import Mathlib.Data.BitVec

set_option maxRecDepth 12000

namespace Rule30Submission.AncestryControl
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
/- The following packed tori and west-step proof are reproduced from RULE30-033,
ClockBranches.lean. Only the two closed walks and their western ancestry costs
below are new to this study. -/
private abbrev Bits := BitVec 30
private def width (s : Bool) : Nat := if s then 155 else 84
private def west (v : Bits × Bits) : Bits × Bits :=
  (v.1.rotateRight 1 ^^^ (v.1 ||| v.2),v.1)
private def walk (s : Bool) : Nat → Bits × Bits
  | 0 => (357913941,if s then 93414489 else 426088025)
  | n+1 => west (walk s n)
private theorem closes (s : Bool) : walk s (width s)=walk s 0 := by
  cases s <;> decide +kernel
private def pair (s : Bool) (x : Int) := walk s ((-x)%(width s:Int)).toNat

private theorem backward (s : Bool) (x : Int) : pair s (x-1)=west (pair s x) := by
  let j:=((-x)%(width s:Int)).toNat
  change walk s ((-(x-1))%(width s:Int)).toNat=west (walk s j)
  by_cases end_ : j+1=width s
  · have wrap : ((-(x-1))%(width s:Int)).toNat=0 := by
      cases s <;> dsimp [j,width] at * <;> omega
    rw [wrap,←closes s,←end_,walk]
  · have step_ : ((-(x-1))%(width s:Int)).toNat=j+1 := by
      cases s <;> dsimp [j,width] at * <;> omega
    rw [step_,walk]

private def field (s : Bool) (t x : Int) := (pair s x).1.getLsbD ((t%30).toNat)

private theorem rot (v : Bits) (t : Int) :
    (v.rotateRight 1).getLsbD ((t%30).toNat)=v.getLsbD (((t+1)%30).toNat) := by
  rw [BitVec.getLsbD_rotateRight_of_lt (by decide : 1<30)]
  split
  · congr 1; omega
  · rw [decide_eq_true (by omega : (t%30).toNat<30),Bool.true_and]; congr 1; omega

private theorem update (s : Bool) (t x : Int) :
    field s (t+1) x = rule (field s t (x-1)) (field s t x) (field s t (x+1)) := by
  have l:=congrArg Prod.fst (backward s x)
  have r:=congrArg Prod.snd (backward s (x+1))
  change (pair s (x-1)).1=(pair s x).1.rotateRight 1 ^^^ ((pair s x).1 ||| (pair s x).2) at l
  change (pair s (x+1-1)).2=(pair s (x+1)).1 at r
  rw [show x+1-1=x by omega] at r
  simp only [field,rule,l,BitVec.getLsbD_xor,BitVec.getLsbD_or,rot,r]
  exact (by decide : ∀ a b c : Bool, a=xor (xor a (b || c)) (b || c)) _ _ _

private theorem clock (s : Bool) (t : Int) : field s t 0=decide (t%2=0) := by
  have tab : ∀ q : Fin 30,(357913941:Bits).getLsbD q.val = decide (q.val%2=0) := by decide +kernel
  have e:=tab ⟨(t%30).toNat,by omega⟩
  change (357913941:Bits).getLsbD (t%30).toNat=decide ((t%30).toNat%2=0) at e
  have same : ((t%30).toNat%2=0) ↔ (t%2=0) := by omega
  rw [show decide ((t%30).toNat%2=0)=decide (t%2=0) from decide_eq_decide.mpr same] at e
  cases s <;> exact e

def physical (b : Bool) (t : Nat) (x : Int) : Bool := field b t x

theorem law (b : Bool) (t : Nat) (x : Int) :
    physical b (t+1) x=rule (physical b t (x-1)) (physical b t x) (physical b t (x+1)) := by
  exact update b (t:Int) x

theorem center (b : Bool) (t : Nat) : physical b t 0=decide (t%2=0) := by
  rw [physical,clock]; apply decide_eq_decide.mpr; omega

def word : List Bool:=[true,false]
def path (b : Bool) (t : Nat) : StripClock.State 4 word :=
  (⟨t%2,by change t%2<2;omega⟩,Strip.restrict 4 (physical b t) 0)

def output (b : Bool) (t : Nat) := physical b t 0 || physical b t 1

theorem common : path false 0=path true 0 := by
  apply Prod.ext
  · rfl
  funext i
  revert i
  decide +kernel

/-- At this phase, extending the common strip by one eastern bit separates
the two starting states. The existence of other loops at that width is open here. -/
theorem first_unshared : physical false 0 6≠physical true 0 6 := by decide +kernel

theorem close (b : Bool) : path b 30=path b 0 := by
  apply Prod.ext
  · rfl
  funext i
  revert i
  cases b <;> decide +kernel

private theorem edge (b : Bool) (t : Nat) :
    StripClock.edge 4 word (path b t) (path b (t+1)) := by
  refine ⟨?_,?_⟩
  · change (t+1)%2=(t%2+1)%2;omega
  · have q:=Strip.physical 4 (physical b) (law b) 0 t
    rw [center] at q
    have val : word[t%2]'(by change t%2<2;omega)=decide (t%2=0) := by
      rcases (by omega : t%2=0 ∨ t%2=1) with z|z <;> simp [z,word]
    exact val ▸ q

/-- The two 30-tick loops beginning in the same seven-site state are each a
projection of a full-space Rule 30 world under the same alternating clock. -/
theorem loops (b : Bool) : GraphLock.Loop (StripClock.edge 4 word) (path false 0) 30 (path b) := by
  have start : path b 0=path false 0:=by cases b <;> simp [common]
  exact ⟨start,(close b).trans start,fun i _=>edge b i⟩

theorem first_split : (∀s<9,output false s=output true s) ∧ output false 9≠output true 9 := by
  have e : ∀s : Fin 9,output false s.val=output true s.val := by decide +kernel
  exact ⟨fun s hi=>e ⟨s,hi⟩,by decide +kernel⟩

/-- The different labels belong to the two physical walks in the strip graph. -/
theorem branch : ¬GraphLock.Agree (StripClock.edge 4 word) (StripClock.label 4 word) := by
  intro fixed
  have eq:=fixed (path false 0) 30 (path false) (path true) (loops false) (loops true)
    9 (by decide)
  exact first_split.2 (by simpa [StripClock.label,path,Strip.physical_mask,output] using eq)

private theorem actual (b : Bool) (t : Nat) (x : Int) :
    evol (physical b 0) t x=physical b t x := by
  induction t generalizing x with
  | zero => rfl
  | succ k ih =>rw [evol,ih,ih,ih,law]

/-- At the launches of these two concrete physical loops the western rows
agree through site −9 and differ at site −10. -/
theorem western :
    (∀d : Nat,d≤9 → physical false 0 (-(d:Int))=physical true 0 (-(d:Int))) ∧
      physical false 0 (-10)≠physical true 0 (-10) := by
  have f:=BranchAncestry.first (physical false 0) (physical true 0) 0 9
    (fun t _=>by rw [actual,actual,center,center])
    (fun t ht=>by simpa [Rule30FiniteMaskedJen.orCol,actual,output] using first_split.1 t ht)
    (by simpa [Rule30FiniteMaskedJen.orCol,actual,output] using first_split.2)
  simpa only [Int.zero_sub,show (-(((9:Nat)+1:Nat):Int))=(-10:Int) by decide] using f

/-- If a singleton realizes all n mixed blocks of these same physical loop
words by age A, all k≤n satisfy this explicit necessary timing inequality. -/
theorem deadline (n k A : Nat) (cut : k≤n) (age : BranchAncestry.Word n→Nat)
    (cap : ∀ w,age w≤A)
    (clock : ∀ w t,t≤n*30 → cell (age w+t) 0=decide (t%2=0))
    (reads : ∀ w (i : Fin n) s,s<30 →
      (cell (age w+(i.val*30+s)) 0 || cell (age w+(i.val*30+s)) 1)=output (w i) s) :
    2^n≤2^k+(A-(k*30+9)) :=
  BranchAncestry.singleton_deadline n 30 9 k A (by decide) cut output first_split.1 first_split.2
    age cap (fun u v t ht=>(clock u t ht).trans (clock v t ht).symm) reads

end Rule30Submission.AncestryControl
