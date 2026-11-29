import Band
import StripWeighted
import StripClock
import StripCore
import Superpose

namespace Rule30Submission.BandCover
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.MovingEval
open Rule30Submission.Sieve Rule30Submission.TileTransfer Rule30Submission.TileBoundary
open Rule30Submission.TileCore Rule30Submission.StripCore Rule30Submission.StripWeighted

/-- Physical bond times its original single-emission response coefficient. -/
def fine (A d s : Nat) (x : Int) : F :=
  bit (response (NestSlice.pulse (A+s) x) d A 0) * bit (Interior.core A (A+s) x)

def point (east : Bool) (p h : Nat) : Int :=
  if east then 2*(p:Int)-h else (h:Int)-2*p

noncomputable def sideSum (A d p : Nat) (east : Bool) : F :=
  ∑ h ∈ Finset.range (2*p), ∑ j ∈ Finset.range p, fine A d (p+j) (point east p h)

private theorem site (A d n s : Nat) (east : Bool) (hi : n≤d) (nonzero : 0<n) :
    let x:=pos east (base east d) n
    fine A d s x = dot (state (n,s)) (masked A east (base east d) (n,s)) := by
  let x:=pos east (base east d) n
  have posn : x.natAbs=d-n := by
    cases east <;> simp only [x,pos,base,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have loc : x.natAbs<d := by omega
  dsimp only
  change fine A d s x=_
  rw [fine,Sieve.impulse _ _ _ _ loc,posn,show d-(d-n)=n by omega]
  have clk : ((A+s:Nat):Int)-A=(s:Int) := by omega
  by_cases here : |x|≤(s:Int)
  · simp only [Interior.core,clk,ite_eq_left here,masked,genuine,dot]
    change _= (state (n,s)).1 * (if |x|≤(s:Int) then (bit (Q (A+s) x),0) else 0).1 +
      (state (n,s)).2 * (if |x|≤(s:Int) then (bit (Q (A+s) x),0) else 0).2
    simp [here]
  · change (state (n,s)).1*bit (if |x|≤((A+s:Nat):Int)-A then _ else false)=
      dot (state (n,s)) (if |x|≤(s:Int) then _ else 0)
    simp [here,dot,bit]

/-- On one side, the complete fine contribution of radii 1,...,2p over
    elapsed ages p,...,2p−1 is exactly the adjoining two original tile reads. -/
theorem side_tiles (A r D : Nat) (east : Bool) (wide : 3≤D) :
    let p:=2^r
    let d:=p*D
    let g:=masked A east (base east d)
    sideSum A d p east = tileRead g r (D-2) 1 + tileRead g r (D-1) 1 := by
  let p:=2^r
  let n:=D-2
  have pp : 0<p := Nat.two_pow_pos r
  have low : 0<n := by dsimp [n]; omega
  have span : p*D=p*n+2*p := by rw [show D=n+2 by dsimp [n]; omega]; ring
  have start : 0<p*n := Nat.mul_pos pp low
  let g:=masked A east (base east (p*D))
  let w (h j : Nat) := dot (state (p*n+h,p+j)) (g (p*n+h,p+j))
  have sample (h j : Nat) (inbox : h<2*p) :
      fine A (p*D) (p+j) (point east p h)=w h j := by
    have ex : point east p h=pos east (base east (p*D)) (p*n+h) := by
      cases east <;> simp only [point,pos,base,Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [ex]
    exact site _ _ _ _ _ (by omega) (by omega)
  dsimp only
  change sideSum A (p*D) p east=tileRead g r n 1+tileRead g r (D-1) 1
  have collected : sideSum A (p*D) p east=∑ h ∈ Finset.range (2*p), ∑ j ∈ Finset.range p,w h j := by
    unfold sideSum
    apply Finset.sum_congr rfl
    intro h hh
    exact Finset.sum_congr rfl (fun j _=>sample h j (Finset.mem_range.mp hh))
  rw [collected,show 2*p=p+p by omega,Finset.sum_range_add]
  simp only [tileRead,tile_exact,rect,show D-1=n+1 by dsimp [n]; omega,Nat.mul_succ]
  dsimp only [w,p]
  simp only [Nat.add_assoc,Nat.mul_zero,Nat.zero_add]

/-- The unique center contribution has zero weight at every fine age of
    this slab when the coarse width is odd. -/
theorem zero_center (A r k j : Nat) (inside : j<2^r) :
    fine A (2^r*(2*k+1)) (2^r+j) 0=0 := by
  have posd : 0<2^r*(2*k+1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have killed : (state (2*k+1,1)).1=0 := congrArg Prod.fst (refine .oo (k,0))
  rw [fine,Sieve.impulse _ _ _ _ (by simp)]
  simp only [Int.natAbs_zero,Nat.sub_zero]
  rw [show 2^r+j=2^r*1+j by omega,StripClock.hold _ _ _ _ inside,killed,zero_mul]

private def crop (q : Nat→Field) (s : Finset (Nat×Int)) (t : Nat) (x : Int) :=
  if (t,x)∈s then q t x else false

private theorem quiet (d A : Nat) (x : Int) : response (fun _ _=>false) d A x=false := by
  induction d using Nat.twoStepInduction generalizing A x with
  | zero => rfl
  | one => rfl
  | more d ih jh => simp [response,ih,jh]

private theorem bit_xor (a b : Bool) : bit (xor a b)=bit a+bit b := by
  cases a <;> cases b <;> decide

private theorem basis (q : Nat→Field) (d A : Nat) (s : Finset (Nat×Int)) :
    bit (response (crop q s) d A 0)=
      ∑ p ∈ s, bit (response (NestSlice.pulse p.1 p.2) d A 0)*bit (q p.1 p.2) := by
  induction s using Finset.induction_on with
  | empty =>
    have zero : crop q ∅=fun _ _=>false := by funext t x; simp [crop]
    rw [zero,quiet]; simp [bit]
  | @insert p s fresh ih =>
    rw [Finset.sum_insert fresh,←ih,add_comm]
    have split : crop q (insert p s)=fun t=>add (crop q s t)
        ((if q p.1 p.2 then NestSlice.pulse p.1 p.2 else fun _ _=>false) t) := by
      funext t x
      rcases p with ⟨a,z⟩
      by_cases hit : (t,x)=(a,z)
      · cases hit; cases h : q t x <;> simp [crop,add,h,fresh,NestSlice.pulse]
      · have off : NestSlice.pulse a z t x=false := by
          by_cases e : t=a
          · simp [NestSlice.pulse,show x≠z by rintro rfl; exact hit (by rw [e])]
          · simp [NestSlice.pulse,e]
        cases q a z <;> simp [crop,add,off,hit]
    rw [split,Region.linear,bit_xor]
    cases h : q p.1 p.2 <;> simp [bit,quiet]

private def address (A p : Nat) (e : Bool) (a : Nat×Nat) := (A+(p+a.2),point e p a.1)

private def box (A p : Nat) (e : Bool) :=
  (Finset.range (2*p) ×ˢ Finset.range p).image (address A p e)

private theorem inject (A p : Nat) (e : Bool) : Function.Injective (address A p e) := by
  rintro ⟨h,j⟩ ⟨l,i⟩ eqn
  apply Prod.ext
  · have comp:=congrArg Prod.snd eqn
    cases e <;> simp only [address,point,Bool.false_eq_true,ite_true,ite_false] at comp <;> omega
  · have comp:=congrArg Prod.fst eqn
    change A+(p+j)=A+(p+i) at comp
    omega

private theorem contains (A p t : Nat) (x : Int) (e : Bool) :
    (t,x)∈box A p e ↔ A+p≤t ∧ t<A+2*p ∧
      (if e then 0<x ∧ x≤2*(p:Int) else -(2*(p:Int))≤x ∧ x<0) := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,mem,eqn⟩:=Finset.mem_image.mp h
    simp only [Finset.mem_product,Finset.mem_range] at mem
    cases e <;> simp only [address,point,Prod.mk.injEq,Bool.false_eq_true,ite_true,ite_false] at eqn ⊢ <;> omega
  · intro h
    cases e
    · simp only [Bool.false_eq_true,ite_false] at h
      apply Finset.mem_image.mpr
      refine ⟨⟨(2*(p:Int)+x).toNat,t-(A+p)⟩,?_,?_⟩
      · simp only [Finset.mem_product,Finset.mem_range]; omega
      · apply Prod.ext <;> simp only [address,point,Bool.false_eq_true,ite_false] <;> omega
    · simp only [ite_true] at h
      apply Finset.mem_image.mpr
      refine ⟨⟨(2*(p:Int)-x).toNat,t-(A+p)⟩,?_,?_⟩
      · simp only [Finset.mem_product,Finset.mem_range]; omega
      · apply Prod.ext <;> simp only [address,point,ite_true] <;> omega

private theorem side_response (A d p : Nat) (e : Bool) :
    bit (response (crop (Interior.core A) (box A p e)) d A 0)=sideSum A d p e := by
  rw [basis,box,Finset.sum_image (fun a _ b _ eqn=>inject A p e eqn)]
  rw [Finset.sum_product]
  rfl

/-- All actual, cone-clipped bonds in one temporal slab, including center. -/
def source (A p t : Nat) (x : Int) : Bool :=
  if A+p≤t ∧ t<A+2*p then Interior.core A t x else false

theorem full_response (A r k : Nat) :
    let p:=2^r
    let d:=p*(2*k+1)
    bit (response (source A p) d A 0)= sideSum A d p false+sideSum A d p true := by
  let p:=2^r
  let d:=p*(2*k+1)
  let q:=Interior.core A
  let west:=crop q (box A p false)
  let east:=crop q (box A p true)
  have eqn : response (source A p) d A 0=response (fun t=>add (west t) (east t)) d A 0 := by
    apply Superpose.sparse_causal
    intro s x l h fired
    change (if A+p≤A+s ∧ A+s<A+2*p then q (A+s) x else false)=
      xor (if (A+s,x)∈box A p false then q (A+s) x else false)
        (if (A+s,x)∈box A p true then q (A+s) x else false)
    simp only [contains,Bool.false_eq_true,ite_false,ite_true]
    by_cases shell : A+p≤A+s ∧ A+s<A+2*p
    · rw [ite_eq_left shell]
      by_cases in_core : |x|≤(s:Int)
      · rcases lt_trichotomy x 0 with neg|zero|pos
        · have f : -(2*(p:Int))≤x ∧ x<0 := by simp only [abs_le] at in_core; omega
          simp [shell.1,shell.2,f,show ¬0<x by omega]
        · subst x
          have posd : 0<d := Nat.mul_pos (Nat.two_pow_pos r) (by omega)
          have ih:=Sieve.impulse d A s 0 (by simpa only [Int.natAbs_zero] using posd)
          simp only [Int.natAbs_zero,Nat.sub_zero,fired,bit,ite_true] at ih
          have age : s=p*1+(s-p) := by omega
          have killed : (state (2*k+1,1)).1=0 := congrArg Prod.fst (refine .oo (k,0))
          rw [age,StripClock.hold r _ 1 (s-p) (by omega),killed] at ih
          exact False.elim (one_ne_zero ih)
        · have f : 0<x ∧ x≤2*(p:Int) := by simp only [abs_le] at in_core; omega
          simp [shell.1,shell.2,f,show ¬x<0 by omega]
      · have quiet_ : q (A+s) x=false := by
          change (if |x|≤((A+s:Nat):Int)-A then _ else false)=false
          exact ite_eq_right (by omega)
        simp [quiet_]
    · have absent (P : Prop) : ¬(A+p≤A+s ∧ A+s<A+2*p ∧ P) := by tauto
      simp only [ite_eq_right shell,ite_eq_right (absent _),Bool.xor_self]
  dsimp only
  change bit (response (source A p) d A 0)=_
  rw [eqn,Region.linear,bit_xor]
  exact congrArg₂ (·+·) (side_response A d p false) (side_response A d p true)

/-- The entire genuine physical band, with both orientations and its
    stationary center at every age, reduces to reflected original cells. -/
theorem complete (A r k : Nat) :
    let p:=2^r
    let T:=A+p
    bit (response (source A p) (p*(6*k+3)) A 0)=
      Band.mirror T (p+1:Nat)+Band.diagonal r T p+Band.mirror T p+Band.mirror (T+p) p := by
  let p:=2^r
  let d:=p*(6*k+3)
  have side_pair (east : Bool) : sideSum A d p east=Band.side A r k east := by
    have h:=side_tiles A r (6*k+3) east (by omega)
    dsimp only at h
    rw [show 6*k+3-2=6*k+1 by omega,show 6*k+3-1=6*k+1+1 by omega] at h
    exact h
  have both:=full_response A r (3*k+1)
  dsimp only at both
  rw [show 2*(3*k+1)+1=6*k+3 by omega] at both
  change bit (response (source A p) d A 0)=_
  exact both.trans ((congrArg₂ (·+·) (side_pair false) (side_pair true)).trans (Band.sparse A r k))

end Rule30Submission.BandCover
