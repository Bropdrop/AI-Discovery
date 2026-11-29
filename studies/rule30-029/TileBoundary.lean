import TileTransfer

namespace Rule30Submission.TileBoundary
open Ruliology.CellularAutomata Rule30Jen Rule30Submission.SourceMemory
open Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.MovingEval

abbrev Grid := Nat → Int → F

/-- Source of a spacetime grid after subtracting the Rule 150 update. -/
def leaf (u : Grid) (i : Site) : State :=
  (u (i.2+1) i.1 + u i.2 i.1 + u i.2 ((i.1:Int)-1) + u i.2 ((i.1:Int)+1),0)

def run : Nat → Grid → Nat → Int → F
  | 0,u,t,x => u t x
  | r+1,u,t,x => run r u t x + run r u (t+2^r) x

def margin : Nat → Grid → Nat → Int → F
  | 0,_,_,_ => 0
  | r+1,u,t,x => u t x + margin r u t x + margin r u (t+2^r) x

/-- The two boundary summaries have no input from spatial columns strictly
    between b and b+p-1. The two adjoining outer columns also enter. -/
def summary (r : Nat) (u : Grid) (t : Nat) (b : Int) : State :=
  let p : Nat := 2^r
  (run r u t (b-1) + margin r u t b + u t b + u (t+p) b + u t (b+p),
   u t b + run r u t (b+p-1) + margin r u t (b+p))

private theorem merge (r : Nat) (u : Grid) (t : Nat) (b : Int) :
    let p : Nat := 2^r
    adj .ee (summary r u t b) + adj .eo (summary r u (t+p) b) +
    adj .oe (summary r u t (b+p)) + adj .oo (summary r u (t+p) (b+p)) =
    summary (r+1) u t b := by
  dsimp only
  apply Prod.ext
  all_goals simp only [summary,adj,Prod.fst_add,Prod.snd_add,run,margin,add_zero,
    show 2^(r+1) = 2^r+2^r by rw [Nat.pow_succ]; omega,Nat.cast_add,
    show t+2^r+2^r=t+(2^r+2^r) by omega,
    show b+(2^r:Nat)+(2^r:Nat)=b+((2^r:Nat)+(2^r:Nat):Int) by omega]
  all_goals ring_nf
  all_goals simp only [show (2:F)=0 by decide,mul_zero,add_zero]

/-- At arbitrary depth the entire two-component tile reads four spatial
    boundary columns of the generating evolution. -/
theorem tile_boundary (u : Grid) (r : Nat) (i : Site) :
    tile (leaf u) r i=summary r u (2^r*i.2) ((2^r:Nat)*(i.1:Int)) := by
  induction r generalizing i with
  | zero =>
    obtain ⟨n,s⟩:=i
    apply Prod.ext <;> simp [tile,leaf,summary,margin,run]
    all_goals ring_nf
    all_goals simp only [show (2:F)=0 by decide,mul_zero]
  | succ r ih =>
    obtain ⟨n,s⟩:=i
    rw [tile,ih,ih,ih,ih]
    simp only [child,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      mul_add,mul_one,
      show 2^r*(2*s)=2^(r+1)*s by rw [Nat.pow_succ,Nat.mul_assoc],
      show (2^r:Nat)*(2*(n:Int))=(2^(r+1):Nat)*(n:Int) by rw [Nat.pow_succ]; push_cast; ring]
    exact merge r u _ _

/-- Adjoining tiles share their two vertical histories. Their facing lanes
    cancel those histories, exposing just four original cells. -/
theorem neighbors (r : Nat) (u : Grid) (t : Nat) (b : Int) :
    let p : Nat := 2^r
    (summary r u t b).2+(summary r u t (b+p)).1 =
      u t b + u t (b+p) + u (t+p) (b+p) + u t (b+p+p) := by
  dsimp [summary]
  ring_nf
  simp only [show (2:F)=0 by decide,mul_zero,add_zero]

/-- Orientation, absolute age and origin of the actual physical tile can
    all vary. Only the four selected vertical columns enter its summaries. -/
def pos (east : Bool) (b x : Int) := if east then b-x else b+x

def grid (A : Nat) (east : Bool) (b : Int) : Grid := fun t x=>
  bit (cell (A+t) (pos east b x))

def genuine (A : Nat) (east : Bool) (b : Int) (i : Site) : State :=
  (bit (Q (A+i.2) (pos east b i.1)),0)

private theorem source (A : Nat) (east : Bool) (b : Int) :
    genuine A east b=leaf (grid A east b) := by
  funext i
  obtain ⟨n,t⟩:=i
  simp only [genuine,leaf,grid,Q,Prod.mk.injEq,eq_self, and_true]
  rw [show A+(t+1)=A+t+1 by omega]
  change _ = bit (rule _ _ _) + _ + _ + _
  cases east <;> simp only [pos,Bool.false_eq_true,ite_false,ite_true,
    show b-((n:Int)-1)=b-n+1 by omega,show b-((n:Int)+1)=b-n-1 by omega,
    show b+((n:Int)-1)=b+n-1 by omega,show b+((n:Int)+1)=b+n+1 by omega]
  · exact (by decide : ∀ l c r : Bool, bit (c && r)=bit (rule l c r)+bit c+bit l+bit r) _ _ _
  · exact (by decide : ∀ l c r : Bool, bit (c && r)=bit (rule l c r)+bit c+bit r+bit l) _ _ _

theorem actual (A : Nat) (east : Bool) (b : Int) (r : Nat) (i : Site) :
    tile (genuine A east b) r i = summary r (grid A east b) (2^r*i.2) ((2^r:Nat)*(i.1:Int)) := by
  rw [source,tile_boundary]

/-- The two facing *actual* lanes of adjacent, equally oriented squares
    leave only four cells of the original singleton. -/
theorem actual_neighbors (A : Nat) (east : Bool) (b : Int) (r n s : Nat) :
    let p := 2^r
    let t := p*s
    let z := (p: Int)*(n:Int)
    let u := grid A east b
    (tile (genuine A east b) r (n,s)).2+
      (tile (genuine A east b) r (n+1,s)).1 =
      u t z + u t (z+p) + u (t+p) (z+p) + u t (z+p+p) := by
  dsimp only
  rw [actual,actual]
  simp only [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact neighbors _ _ _ _

end Rule30Submission.TileBoundary
