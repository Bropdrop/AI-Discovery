import R029

namespace Rule30Submission.CutTile
open Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.TileBoundary
open Rule30Submission.TileCore Rule30Submission.MovingEval

/-- A diagonal mask in the sieve's depth and elapsed-time coordinates. -/
def clip (d : Nat) (g : Site → State) (j : Site) : State :=
  if d≤j.1+j.2 then g j else 0

def threshold (r : Nat) (i : Site) := 2^r*(i.1+i.2+1)

private theorem zero_tile (r : Nat) (i : Site) : tile (fun _ => 0) r i=0 := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp [tile,ih,adj]

/-- In a straddling square, the first child is empty, the last is full, and
    the two remaining children meet exactly the same diagonal at half scale. -/
private theorem split (g : Site → State) (r : Nat) (i : Site) :
    tile (clip (threshold (r+1) i) g) (r+1) i =
      adj .eo (tile (clip (threshold r (child .eo i)) g) r (child .eo i)) +
      adj .oe (tile (clip (threshold r (child .oe i)) g) r (child .oe i)) +
      adj .oo (tile g r (child .oo i)) := by
  obtain ⟨n,s⟩:=i
  have pp := Nat.two_pow_pos r
  let p := 2^r
  have th : threshold (r+1) (n,s) = p*(2*n)+p*(2*s)+2*p := by
    simp [threshold,p,Nat.pow_succ]; ring
  have e : threshold r (child .eo (n,s)) = threshold (r+1) (n,s) := by
    simp [child,threshold,Nat.pow_succ]; ring
  have w : threshold r (child .oe (n,s)) = threshold (r+1) (n,s) := by
    simp [child,threshold,Nat.pow_succ]; ring
  have blank : tile (clip (threshold (r+1) (n,s)) g) r (child .ee (n,s))=0 := by
    rw [← zero_tile r (child .ee (n,s))]
    apply local_tile
    rintro ⟨x,t⟩ h
    change p*(2*n)≤x ∧ x<p*(2*n)+p ∧ p*(2*s)≤t ∧ t<p*(2*s)+p at h
    simp only [clip,th]
    exact ite_eq_right (by omega)
  have full : tile (clip (threshold (r+1) (n,s)) g) r (child .oo (n,s))=
      tile g r (child .oo (n,s)) := by
    apply local_tile
    rintro ⟨x,t⟩ h
    change p*(2*n+1)≤x ∧ x<p*(2*n+1)+p ∧ p*(2*s+1)≤t ∧ t<p*(2*s+1)+p at h
    simp only [Nat.mul_add,Nat.mul_one] at h
    simp only [clip,th]
    exact ite_eq_left (by omega)
  simp only [tile,blank,full,e,w]
  simp [adj]

/-- Only one child remains cut in the surviving readout; the other
    contributing child supplies its ordinary full-square second readout. -/
def fringe (g : Site → State) : Nat → Site → F
  | 0,_ => 0
  | r+1,i => fringe g r (child .oe i)+(tile g r (child .oo i)).2

theorem reduce (g : Site → State) (r : Nat) (i : Site) :
    tile (clip (threshold r i) g) r i=(0,fringe g r i) := by
  induction r generalizing i with
  | zero => obtain ⟨n,s⟩:=i; simp [tile,threshold,clip,fringe]; rfl
  | succ r ih => rw [split,ih,ih]; simp [adj,fringe]

/-- Each doubling adds a sample of the moving boundary and of the fixed
    column at the starting age. This uses r moving samples at width 2^r. -/
def taps : Nat → Grid → Nat → Int → F
  | 0,_,_,_ => 0
  | r+1,u,t,R => taps r u t R+u t R+u (t+2^r) (R-2^r)

def face (r : Nat) (u : Grid) (t : Nat) (R : Int) :=
  run r u t (R-1)+margin r u t R+u t (R-1)+taps r u t R

private theorem double_face (r : Nat) (u : Grid) (t : Nat) (R : Int) :
    face r u t R+(summary r u (t+2^r) (R-(2^r:Nat))).2=face (r+1) u t R := by
  simp only [face,summary,run,margin,taps,sub_add_cancel]
  push_cast
  ring_nf
  simp only [show (2:F)=0 by decide,mul_zero,add_zero]

theorem actual_fringe (A : Nat) (east : Bool) (b : Int) (r : Nat) (i : Site) :
    fringe (genuine A east b) r i =
      face r (grid A east b) (2^r*i.2) ((2^r:Nat)*(i.1:Int)+(2^r:Nat)) := by
  induction r generalizing i with
  | zero =>
    simp [fringe,face,taps,run,margin,CharTwo.add_self_eq_zero]
  | succ r ih =>
    obtain ⟨n,s⟩ := i
    rw [fringe,ih,actual]
    let p := 2^r
    let R : Int := (2^(r+1):Nat) * (n:Int) + (2^(r+1):Nat)
    have size : 2^(r+1)=p+p := by dsimp [p]; rw [Nat.pow_succ]; omega
    have site : (p:Int)*((2*n+1:Nat):Int) = R-p := by
      change (p:Int)*((2*n+1:Nat):Int) = ((2^(r+1):Nat):Int)*n+((2^(r+1):Nat):Int)-p
      rw [size]; push_cast; ring
    have term : (p:Int)*((2*n+1:Nat):Int)+p=R := by rw [site]; omega
    have time₁ : p*(2*s)=2^(r+1)*s := by rw [size]; ring
    have time₂ : p*(2*s+1)=2^(r+1)*s+p := by rw [size]; ring
    change face r _ (p*(2*s)) ((p:Int)*((2*n+1:Nat):Int)+p) +
      (summary r _ (p*(2*s+1)) ((p:Int)*((2*n+1:Nat):Int))).2 = face (r+1) _ _ R
    rw [term,site,time₁,time₂]
    exact double_face r _ _ R

/-- The actual masked core on either half, with absolute depth index increasing
    toward the center. The right side is a two-column readout and a logarithmic
    number of moving-boundary cells. The first coefficient component disappears. -/
theorem actual_core (A r n s : Nat) (east : Bool) :
    let i : Site := (n,s)
    let d := threshold r i
    let b : Int := if east then (d:Int) else -(d:Int)
    tile (masked A east b) r i =
      (0,face r (grid A east b) (2^r*s) ((2^r:Nat)*(n:Int)+(2^r:Nat))) := by
  dsimp only
  let i : Site := (n,s)
  let d := threshold r i
  let b : Int := if east then (d:Int) else -(d:Int)
  have eqn : tile (masked A east b) r i = tile (clip d (genuine A east b)) r i := by
    apply local_tile
    rintro ⟨x,t⟩ h
    let p := 2^r
    change p*n≤x ∧ x<p*n+p ∧ p*s≤t ∧ t<p*s+p at h
    have size : d=p*n+p*s+p := by dsimp [d,i,threshold,p]; ring
    have room : x≤d := by omega
    have same : |pos east b (x:Int)|≤(t:Int) ↔ d≤x+t := by
      cases east <;> simp [pos,b,abs_le] <;> omega
    simp only [masked,clip,same]
  exact eqn.trans ((reduce (genuine A east b) r i).trans
    (congrArg (fun z=>(0,z)) (actual_fringe A east b r i)))

end Rule30Submission.CutTile
