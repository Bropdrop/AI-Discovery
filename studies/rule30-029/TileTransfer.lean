import Sieve

namespace Rule30Submission.TileTransfer
open Rule30Submission.Sieve
open scoped BigOperators

def dot (z v : State) : F := z.1 * v.1 + z.2 * v.2

/-- The transpose of each binary transition, acting from the leaves to the root. -/
def adj : Digit → State → State
  | .ee, (a,b) => (a+b,b)
  | .eo, (a,_) => (a,0)
  | .oe, (a,b) => (a,a+b)
  | .oo, (_,b) => (0,b)

theorem transpose (d : Digit) (z v : State) : dot z (adj d v)=dot (step d z) v := by
  obtain ⟨a,b⟩ := z
  obtain ⟨c,e⟩ := v
  cases d <;> simp [dot,adj,step] <;> ring

private theorem dot_add (z a b : State) : dot z (a+b)=dot z a+dot z b := by
  simp [dot]
  ring

/-- Summaries run from arbitrary two-component leaf data back to the root. -/
def tile (g : Site → State) : Nat → Site → State
  | 0,i => g i
  | r+1,i =>
      adj .ee (tile g r (child .ee i)) + adj .eo (tile g r (child .eo i)) +
      adj .oe (tile g r (child .oe i)) + adj .oo (tile g r (child .oo i))

/-- Forward traversal, with an arbitrary choice of the incoming coefficient state. -/
def read (g : Site → State) : Nat → Site → State → F
  | 0,i,z => dot z (g i)
  | r+1,i,z =>
      read g r (child .ee i) (step .ee z) + read g r (child .eo i) (step .eo z) +
      read g r (child .oe i) (step .oe z) + read g r (child .oo i) (step .oo z)

theorem duality (g : Site → State) (r : Nat) (i : Site) (z : State) :
    dot z (tile g r i)=read g r i z := by
  induction r generalizing i z with
  | zero => rfl
  | succ r ih => simp only [tile,read,dot_add,transpose,ih]

/-- An actual Cartesian square, with the first coordinate the depth index
    and the second the elapsed age. Each site contributes exactly once. -/
def rect (p : Nat) (i : Site) (h : Site → F) : F :=
  ∑ n ∈ Finset.range p, ∑ s ∈ Finset.range p, h (p*i.1+n,p*i.2+s)

private theorem rect_double (p : Nat) (i : Site) (h : Site → F) :
    rect (2*p) i h=rect p (child .ee i) h+rect p (child .eo i) h+
      rect p (child .oe i) h+rect p (child .oo i) h := by
  obtain ⟨a,b⟩ := i
  unfold rect
  simp only [child,show 2*p=p+p by omega,Finset.sum_range_add,Finset.sum_add_distrib]
  simp only [Nat.two_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  ac_rfl

/-- No assumption is needed on the leaf values. The two numbers returned by
    tile give exactly the true weighted sum on the corresponding dyadic square. -/
theorem tile_exact (g : Site → State) (r : Nat) (i : Site) :
    dot (state i) (tile g r i) =
      rect (2^r) i (fun j => dot (state j) (g j)) := by
  induction r generalizing i with
  | zero => simp [tile,rect]
  | succ r ih =>
    rw [show 2^(r+1)=2*2^r by rw [Nat.pow_succ,Nat.mul_comm],rect_double]
    simp only [tile,dot_add,transpose,←refine,ih]

end Rule30Submission.TileTransfer
