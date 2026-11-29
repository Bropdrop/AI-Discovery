import Interior

namespace Rule30Submission.BondErase
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.Interior

abbrev read (q : Nat → Field) (n t : Nat) := response q n t 0

-- The input is supported at elapsed times <L and only in the expanding central cone.
def Prefix (q : Nat → Field) (L : Nat) : Prop :=
  ∀ t x, L≤t ∨ x< -(t:Int) ∨ (t:Int)<x → q t x=false

def Box (q : Nat → Field) (L : Nat) : Prop :=
  ∀ t x, L≤t ∨ x< -(L:Int) ∨ (L:Int)<x → q t x=false

private theorem prefix_box {q : Nat → Field} {L : Nat} (h : Prefix q L) : Box q L := by
  intro t x e
  apply h
  by_cases L≤t <;> omega

private theorem after_time (q : Nat → Field) (L n t : Nat) (h : Box q L) (late : L≤t) :
    read q n t=false := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => exact h _ _ (Or.inl late)
  | more n ih jh =>
    change xor (xor (xor (read q (n+1) (t+1)) (read q (n+1) t)) (read q n t))
      (xor (q t _) (q t _))=false
    rw [jh _ (by omega),jh _ late,ih _ late,h _ _ (Or.inl late),h _ _ (Or.inl late)]; rfl

private theorem homogeneous (q : Nat → Field) (L n t : Nat) (h : Box q L) (late : L≤n) :
    read q (n+2) t=xor (xor (read q (n+1) (t+1)) (read q (n+1) t)) (read q n t) := by
  change xor _ (xor (q t (0-(n+1:Nat))) (q t (0+(n+1:Nat))))=_
  rw [h _ _ (by by_cases L≤t <;> omega),h _ _ (by by_cases L≤t <;> omega),Bool.xor_self,Bool.xor_false]

private theorem stride (q : Nat → Field) (L k n t : Nat) (h : Box q L) (late : L≤n) :
    read q (n+2*2^k) t =
    xor (xor (read q (n+2^k) (t+2^k)) (read q (n+2^k) t)) (read q n t) := by
  induction k generalizing n t with
  | zero => exact homogeneous q L n t h late
  | succ k ih =>
    let p := 2^k
    have ppos : 0<p := Nat.two_pow_pos k
    let a := n+2*p
    have outer := ih a t (by dsimp [a]; omega)
    have mid₁ := ih (n+p) (t+p) (by omega)
    have mid₂ := ih (n+p) t (by omega)
    have first := ih n t late
    change read q (a+2*p) t=xor (xor (read q (a+p) (t+p)) (read q (a+p) t)) (read q a t) at outer
    change read q (n+p+2*p) (t+p)=xor (xor (read q (n+p+p) (t+p+p)) (read q (n+p+p) (t+p))) (read q (n+p) (t+p)) at mid₁
    change read q (n+p+2*p) t=xor (xor (read q (n+p+p) (t+p)) (read q (n+p+p) t)) (read q (n+p) t) at mid₂
    change read q a t=xor (xor (read q (n+p) (t+p)) (read q (n+p) t)) (read q n t) at first
    rw [show 2^(k+1)=2*p by dsimp [p]; rw [Nat.pow_succ]; omega,
      show n+2*(2*p)=a+2*p by dsimp [a]; omega,outer]
    rw [show n+p+2*p=a+p by dsimp [a]; omega,
      show n+p+p=a by dsimp [a]; omega,show t+p+p=t+2*p by omega] at mid₁
    rw [show n+p+2*p=a+p by dsimp [a]; omega,show n+p+p=a by dsimp [a]; omega] at mid₂
    rw [mid₁,mid₂]
    change xor (xor (xor (xor (read q a (t+2*p)) (read q a (t+p))) (read q (n+p) (t+p)))
      (xor (xor (read q a (t+p)) (read q a t)) (read q (n+p) t))) (read q a t)=
      xor (xor (read q a (t+2*p)) (read q a t)) (read q n t)
    generalize read q a t=b at *
    generalize read q a (t+2*p)=c
    generalize read q a (t+p)=e
    generalize read q (n+p) (t+p)=f at *
    generalize read q (n+p) t=g at *
    generalize read q n t=l at *
    rw [first]
    exact (by decide : ∀ c e f g l : Bool,
      xor (xor (xor (xor c e) f) (xor (xor e (xor (xor f g) l)) g)) (xor (xor f g) l) =
      xor (xor c (xor (xor f g) l)) l) _ _ _ _ _

private theorem cycle (q : Nat → Field) (L k n t : Nat) (h : Box q L) (late : L≤n)
    (cap : L≤2^k) : read q (n+3*2^k) t=read q n t := by
  let p := 2^k
  have first := stride q L k n t h late
  have second := stride q L k (n+p) t h (by omega)
  rw [after_time q L _ (t+2^k) h (by omega),Bool.false_xor] at first second
  change read q (n+2*p) t=xor (read q (n+p) t) (read q n t) at first
  change read q (n+p+2*p) t=xor (read q (n+p+p) t) (read q (n+p) t) at second
  rw [show n+3*2^k=n+p+2*p by dsimp [p]; omega,second,show n+p+p=n+2*p by omega,first]
  simp [Bool.xor_left_comm,Bool.xor_comm]

theorem compact_tail_period (q : Nat → Field) (L k n m t : Nat) (h : Box q L)
    (late : L≤n) (cap : L≤2^k) : read q (n+m*(3*2^k)) t=read q n t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,cycle _ L _ _ _ h (by omega) cap,ih]

-- Recover equality at smaller widths, only inside the backward induction triangle.
theorem prefix_erased (q : Nat → Field) (L k d : Nat) (h : Prefix q L)
    (cap : L≤2^k) (width : 3*2^k ∣ d) : read q d 0=false := by
  obtain ⟨m,hm⟩ := width
  have per (n t : Nat) (hn : L≤n) : read q (n+d) t=read q n t := by
    rw [hm,Nat.mul_comm (3*2^k) m]; exact compact_tail_period q L k n m t (prefix_box h) hn cap
  have back (j : Nat) : ∀ n t, L≤n+j → t≤n → read q (n+d) t=read q n t := by
    induction j with
    | zero => intro n t hn _; exact per _ _ (by omega)
    | succ j ih =>
      intro n t hn ht
      have left (v : Nat) (hvn : t<v) (a : Int) (far : a= -(v:Int) ∨ a=v) : q t a=false :=
        h _ _ (by rcases far with rfl|rfl <;> omega)
      have eqn (v : Nat) (hvn : t≤v) :
          read q (v+2) t = xor (xor (read q (v+1) (t+1)) (read q (v+1) t)) (read q v t) := by
        change xor _ (xor (q t (0-(v+1:Nat))) (q t (0+(v+1:Nat))))=_
        rw [left (v+1) (by omega) _ (by omega),left (v+1) (by omega) _ (by omega),Bool.xor_self,Bool.xor_false]
      have e := ih (n+2) t (by omega) (by omega)
      rw [show n+2+d=n+d+2 by omega,eqn (n+d) (by omega),eqn n ht,
        show n+d+1=n+1+d by omega,ih (n+1) (t+1) (by omega) (by omega),ih (n+1) t (by omega) (by omega)] at e
      exact Bool.xor_right_inj.mp e
  change read q d 0=read q 0 0
  simpa only [Nat.zero_add] using back L 0 0 (by omega) (by omega)

def actual_prefix (A L : Nat) (s : Nat) : Field :=
  fun x => if s<L ∧ -(s:Int)≤x ∧ x≤s then Q (A+s) x else false

theorem singleton_prefix (A L k d : Nat) (cap : L≤2^k) (width : 3*2^k∣d) :
    read (actual_prefix A L) d 0=false := by
  apply prefix_erased _ L k _ _ cap width
  intro t x e
  simp only [actual_prefix,ite_eq_right (by omega : ¬(t<L ∧ -(t:Int)≤x ∧ x≤(t:Int)))]

-- Relative elapsed coordinates. Every retained emission lies in the late part of the cone.
def actual_tail (A L : Nat) (s : Nat) : Field :=
  fun x => if L≤s ∧ -(s:Int)≤x ∧ x≤s then Q (A+s) x else false

private theorem shifted (q : Nat → Field) (A d s : Nat) (x : Int) :
    response q d (A+s) x=response (fun j => q (A+j)) d s x := by
  induction d using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more n ih jh =>
    simp only [response,show A+s+1=A+(s+1) by omega,jh,ih]

theorem core_tail (A L k d : Nat) (cap : L≤2^k) (width : 3*2^k∣d) :
    response (core A) d A 0=read (actual_tail A L) d 0 := by
  have part : (fun s => core A (A+s)) = fun s =>
      add (actual_prefix A L s) (actual_tail A L s) := by
    funext s x
    have i : (|x|≤((A+s:Nat):Int)-A) ↔ -(s:Int)≤x ∧ x≤s := by
      rw [abs_le]; omega
    simp only [core,actual_prefix,actual_tail,add,i]
    by_cases early : s<L <;> by_cases inside : -(s:Int)≤x ∧ x≤s <;>
      simp [early,inside,show (L≤s) ↔ ¬s<L by omega]
  have h := shifted (core A) A d 0 0
  rw [Nat.add_zero,part,Region.linear] at h
  change response (core A) d A 0=xor (read (actual_prefix A L) d 0) (read (actual_tail A L) d 0) at h
  rw [singleton_prefix A L k d cap width,Bool.false_xor] at h
  exact h

theorem late_corner (d L k : Nat) (large : 256≤d) (phase : 256∣d)
    (cap : L≤2^k) (width : 3*2^k∣d) :
    Diamond.bonds d (18+d) 0 = xor (!(Joined.seam (d-2) (18+d))) (read (actual_tail (18+d) L) d 0) := by
  rw [corner_core d large phase,core_tail _ _ _ _ cap width]

end Rule30Submission.BondErase
