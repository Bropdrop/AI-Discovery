import BondErase
import BondPulse

namespace Rule30Submission.BondFringe
open Rule30Submission.SourceMemory Rule30Submission.Scale
open Rule30Submission.BondErase

def Fringe (q : Nat → Field) (L : Nat) : Prop :=
  ∀ t x, L≤t ∨ x < -(t:Int)-1 ∨ (t:Int)+1 < x → q t x=false

def pair (q : Nat → Field) (n : Nat) := xor (q n (-(n:Int)-1)) (q n ((n:Int)+1))

def total (q : Nat → Field) : Nat → Bool
  | 0 => false
  | n+1 => xor (total q n) (pair q n)

private theorem step (q : Nat → Field) (n t : Nat) :
    read q (n+2) t = xor (xor (xor (read q (n+1) (t+1)) (read q (n+1) t)) (read q n t))
      (xor (q t (-(n:Int)-1)) (q t ((n:Int)+1))) := by
  change xor _ (xor (q t (0-(n+1:Nat))) (q t (0+(n+1:Nat))))=_
  rw [show (0:Int)-(n+1:Nat)= -(n:Int)-1 by omega,show (0:Int)+(n+1:Nat)=(n:Int)+1 by omega]

theorem sharp (q : Nat → Field) (L k d : Nat) (source : Fringe q L)
    (cap : L≤2^k) (hd : 0<d) (width : 3*2^k∣d) : read q d 0=total q L := by
  have bounds : Box q L := by
    intro t x e
    apply source
    by_cases L≤t <;> omega
  obtain ⟨m,hm⟩ := width
  have big : L≤d := by
    have hp := Nat.two_pow_pos k
    have hpos : 0<m := by by_contra! h; simp [show m=0 by omega] at hm; omega
    have z := Nat.mul_le_mul_left (3*2^k) hpos
    omega
  have per (n t : Nat) (hn : L≤n) : read q (n+d) t=read q n t := by
    rw [hm,Nat.mul_comm (3*2^k) m]; exact compact_tail_period q L k n m t bounds hn cap
  -- Below the diagonal there is no source term during backward induction.
  have back (j : Nat) : ∀ n t, L≤n+j → t<n → read q (n+d) t=read q n t := by
    induction j with
    | zero => intro n t hn _; exact per _ _ (by omega)
    | succ j ih =>
      intro n t hn ht
      have empty (v : Nat) (hvn : t<v) : read q (v+2) t =
          xor (xor (read q (v+1) (t+1)) (read q (v+1) t)) (read q v t) := by
        rw [step,source _ _ (by omega),source _ _ (by omega),Bool.xor_self,Bool.xor_false]
      have e := ih (n+2) t (by omega) (by omega)
      rw [show n+2+d=n+d+2 by omega,empty (n+d) (by omega),empty n ht,
        show n+d+1=n+1+d by omega,ih (n+1) (t+1) (by omega) (by omega),ih (n+1) t (by omega) (by omega)] at e
      exact Bool.xor_right_inj.mp e
  have below (n t : Nat) (lt : t<n) := back L n t (by omega) lt
  let diag (n : Nat) := xor (read q (n+d) n) (read q n n)
  -- On the diagonal there are exactly two inputs, at spatial offsets ±(n+1).
  have next (n : Nat) : diag (n+1)=xor (diag n) (pair q n) := by
    have e := below (n+2) n (by omega)
    rw [show n+2+d=n+d+2 by omega,step,step,source n (-(↑(n+d):Int)-1) (by omega),
      source n ((n+d:Nat)+1) (by omega),Bool.xor_self,Bool.xor_false,
      show n+d+1=n+1+d by omega,below (n+1) n (by omega)] at e
    unfold diag pair
    generalize read q (n+1+d) (n+1)=a at *
    generalize read q (n+1) n=b at *
    generalize read q (n+d) n=c at *
    generalize read q (n+1) (n+1)=f at *
    generalize read q n n=g at *
    generalize q n (-(n:Int)-1)=h at *
    generalize q n ((n:Int)+1)=i at *
    exact (by decide : ∀ a b c f g h i : Bool,
      xor (xor a b) c = xor (xor (xor f b) g) (xor h i) →
      xor a f=xor (xor c g) (xor h i)) _ _ _ _ _ _ _ e
  have accumulated (n : Nat) : diag n=xor (diag 0) (total q n) := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [next,ih,total,Bool.xor_assoc]
  have last := accumulated L
  change xor (read q (L+d) L) (read q L L)=xor (xor (read q (0+d) 0) false) (total q L) at last
  rw [per L L le_rfl,Bool.xor_self,Nat.zero_add,Bool.xor_false] at last
  exact (by decide : ∀ a b : Bool,false=xor a b → a=b) _ _ last

def trial (A L t : Nat) : Field := fun x =>
  if t<L then BondPulse.change A t x else false

theorem trial_loss (A L k d : Nat) (cap : L≤2^k) (hd : 0<d) (width : 3*2^k∣d) :
    read (trial A L) d 0= !(BondPulse.front A L) := by
  have support : Fringe (trial A L) L := by
    intro t x bad
    by_cases e : t<L
    · rw [trial,ite_eq_left e,BondPulse.partition,BondPulse.inner,BondPulse.pulse,
        ite_eq_right (by omega : ¬(-(t:Int)≤x ∧ x≤t)),decide_eq_false (by omega : x≠ -(t:Int)-1)]; rfl
    · simp [trial,e]
  rw [sharp _ L k d support cap hd width]
  have result (i : Nat) (hi : i≤L) : total (trial A L) i= !(BondPulse.front A i) := by
    induction i with
    | zero => simp [total,BondPulse.front,BondPulse.delta,BondPulse.altered]
    | succ i ih =>
      have right : BondPulse.change A i ((i:Int)+1)=false := by
        rw [BondPulse.partition,BondPulse.inner,BondPulse.pulse,
          ite_eq_right (by omega : ¬(-(i:Int)≤(i:Int)+1 ∧ (i:Int)+1 ≤ (i:Int))),
          decide_eq_false (by omega : (i:Int)+1≠ -(i:Int)-1)]; rfl
      rw [total,ih (by omega),pair,trial,trial,ite_eq_left (by omega : i<L),right,
        ←show BondPulse.exterior A i=BondPulse.change A i (-(i:Int)-1) from rfl,
        BondPulse.loss,ite_eq_left (by omega : i<L),Bool.xor_false]
      cases BondPulse.front A i <;> cases BondPulse.front A (i+1) <;> rfl
  exact result L le_rfl

end Rule30Submission.BondFringe
