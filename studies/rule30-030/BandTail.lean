import BandCover

namespace Rule30Submission.BandTail
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals
open Rule30Submission.SourceDecoder Rule30Submission.SnapshotTransfer Rule30Submission.SourceMemory
open Rule30Submission.MovingEval Rule30Submission.Scale Rule30Submission.BondErase Rule30Submission.Sieve

/-- A reflected read of a bond packet advanced from the exact singleton initialization. -/
def pair (t : Nat) (x : Int) : F :=
  let u:=row (advance initial t)
  bit (u x)+bit (u (-x))

private theorem decoded (t : Nat) (x : Int) : pair t x=Band.mirror t x := by
  simp only [pair,anchored,row_exact cell (fun _ _=>rfl) t (t:Int) (cell_eq_false_of_gt t),Band.mirror]

/-- Only r reflected reads are taken at new moving locations. -/
def along : Nat → Nat → Int → F
  | 0,_,_ => 0
  | r+1,t,h => along r t h+pair t h+pair (t+2^r) (h+2^r)

private theorem along_eq (r t : Nat) (h : Int) : along r t h=Band.diagonal r t h := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [along,Band.diagonal,ih,decoded]

def boundary (A r : Nat) : F :=
  let p : Nat := 2^r
  let t:=A+p
  pair t (p+1:Nat)+along r t p+pair t p+pair (t+p) p

private theorem bit_plus (u v : Bool) : bit (xor u v)=bit u+bit v := by cases u <;> cases v <;> decide

private theorem shift (q : History) (A d s : Nat) (x : Int) :
    response (fun t=>q (A+t)) d s x=response q d (A+s) x := by
  induction d using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more j i₁ i₂ => simp only [response,show A+(s+1)=A+s+1 by omega,i₁,i₂]

/-- Replace every genuine source from the first 2p ages of the full core by
    the boundary term. All remaining genuine sources have elapsed age ≥2p. -/
theorem reduce (A r k : Nat) :
    let p : Nat:=2^r
    let d:=p*(6*k+3)
    bit (response (Interior.core A) d A 0)=boundary A r+bit (read (actual_tail A (2*p)) d 0) := by
  dsimp only
  let p : Nat:=2^r
  let d:=p*(6*k+3)
  have div : 3*p∣d := ⟨2*k+1,by dsimp only [d]; ring⟩
  have old := core_tail A p r d le_rfl div
  have cut : actual_tail A p=fun s=>add (BandCover.source A p (A+s)) (actual_tail A (2*p) s) := by
    funext s x
    have inside : |x|≤((A+s:Nat):Int)-A ↔ -(s:Int)≤x ∧ x≤s := by rw [abs_le]; omega
    simp only [actual_tail,BandCover.source,Interior.core,inside,add,
      show (A+p≤A+s) ↔ p≤s by omega,show (A+s<A+2*p) ↔ s<2*p by omega]
    by_cases hit : -(s:Int)≤x ∧ x≤s <;> by_cases a : p≤s <;> by_cases b : 2*p≤s <;>
      simp only [hit,a,b,show (s<2*p) ↔ ¬2*p≤s by omega] <;> simp_all
    omega
  have a:=BandCover.complete A r k
  change bit (response _ d A 0)=_ at a
  rw [old,cut]
  unfold BondErase.read
  rw [Region.linear,bit_plus,shift,Nat.add_zero,a]
  simp only [boundary,along_eq,decoded,d,p]

/-- For each proposed period the same divisibility step works before the
    transient and scale are chosen. An independent disagreement with this
    residual at one sufficiently late width is still required. -/
theorem qualifying (P : Nat) (pos : 0<P) :
    ∃ v k : Nat, ∀ r T : Nat,
      let j:=v+r
      let p : Nat:=2^j
      let d:=p*(6*k+3)
      let A:=18+d
      2^r≤d ∧ (T≤A → (∀ t≥T, cell (t+P) 0=cell t 0) →
        boundary A j+bit (read (actual_tail A (2*p)) d 0)=bit (Joined.seam (d-2) A)) := by
  obtain ⟨K,hK,phase,need⟩:=Qualified.required_core P pos
  obtain ⟨v,m,⟨k,hk⟩,fac⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : K≠0)
  refine ⟨v,k,?_⟩
  intro r T
  dsimp only
  let p := 2^(v+r)
  let d:=p*(6*k+3)
  have form : d=2^r*(3*K) := by dsimp [d,p]; rw [fac,hk,pow_add]; ring
  have div : K∣d := ⟨3*2^r,by rw [form]; ring⟩
  have grow : 2^r≤d := by rw [form]; exact Nat.le_mul_of_pos_right _ (by omega)
  have wide : 256≤d := Nat.le_of_dvd ((Nat.two_pow_pos r).trans_le grow) (dvd_trans phase div)
  refine ⟨grow,fun late_ per=>?_⟩
  exact (reduce (18+d) (v+r) k).symm.trans (congrArg bit (need d wide div T late_ per))

end Rule30Submission.BandTail
