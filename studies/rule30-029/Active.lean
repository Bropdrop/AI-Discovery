import Mathlib.FieldTheory.Finite.Basic
import MaskApex
import Translated

namespace Rule30Submission.Active
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.NestSlice
open Rule30Submission.MaskApex

private theorem quiet (f : Nat → Field) (B : Nat) (off : ∀ t<B, ∀ x, f t x=false)
    (t : Nat) (early : t≤B) (x : Int) : integrate f t x=false := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [integrate,add,L,three,ih (by omega),off t (by omega),Bool.false_xor]

/-- Dyadic diamonds with one terminal age assign identical weights to every
    source after the later start, including sources in its exterior. -/
theorem shared_suffix (f : Nat→Field) (k l S T : Nat) (x : Int) (start : S≤T)
    (finish : S+2^k=T+2^l) (off : ∀ t<T, ∀ z, f t z=false) :
    response f (2^k) S x=response f (2^l) T x := by
  have left := green f (2^k) S x
  have right := green f (2^l) T x
  simp only [power_echo,boundary,quiet f T off S start,quiet f T off T le_rfl,
    finish,Bool.xor_false,Bool.false_xor] at left right
  exact left.symm.trans right


/-- Restrict the *same* singleton spacetime to its third translated cone;
    the argument t is elapsed time from the outer restart A. -/
def thirdSource (A k t : Nat) (x : Int) :=
  if Translated.inside k 2 0 t x then Q (A+t) x else false

private theorem shift_source (f : Nat→Field) (A n t : Nat) (x : Int) :
    response (fun j=>f (A+j)) n t x=response f n (A+t) x := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,ih,jh,Nat.add_assoc]

theorem actual_third (A k m : Nat) (odd : m%2=1) :
    response (thirdSource A k) (2^k*(3*m)) 0 0 =
      response (Interior.core (A+2^k*2)) (2^k) (A+2^k*2) 0 := by
  have supp : Translated.Cone (thirdSource A k) (2^k) 2 0 := by
    intro t x h
    have yes : Translated.inside k 2 0 t x := by
      by_contra no; simp [thirdSource,no] at h
    have ⟨lo,hi,w,e⟩:=yes
    refine ⟨t-2^k*2,?_,by omega,w,e⟩
    change t<2^k*(2+1) at hi
    omega
  rw [Translated.factor _ _ _ _ _ supp,Translated.third_block m odd,Bool.true_and,Int.mul_zero,
    ←shift_source (Interior.core (A+2^k*2)) A]
  apply Interior.causal
  intro s y h₁ h₂
  have young : s<2^k := by omega
  have local_clock : Translated.inside k 2 0 (2^k*2+s) y ↔ |y|≤(s:Int) := by
    simp only [Translated.inside,Int.mul_zero,sub_zero,zero_sub,Nat.add_sub_cancel_left,abs_le]
    omega
  have clk : ((A+(2^k*2+s):Nat):Int)-(A+2^k*2:Nat)=(s:Int) := by omega
  simp only [thirdSource,Interior.core,local_clock,clk]

def prefixCore (S T t : Nat) (x : Int) := if t<T then Interior.core S t x else false

/-- Two genuine active cones ending at the same age. Every nonlinear emission
    at or after T is eliminated in their difference. The remaining correction
    consists of actual cellular samples along the two diagonals through (T,0)
    and four cells of that starting row. -/
theorem compare (k l S T : Nat) (room : S+2^l≤T) (finish : S+2^k=T+2^l) :
    xor (response (Interior.core S) (2^k) S 0) (response (Interior.core T) (2^l) T 0) =
      xor (response (prefixCore S T) (2^k) S 0)
        (xor (diag T l)
          (xor (xor (cell T 1) (cell T (-1)))
               (xor (cell T (2^l:Nat)) (cell T (-(2^l:Nat):Int))))) := by
  let late (t : Nat) (x : Int) := if T≤t then Interior.core S t x else false
  have split : Interior.core S=fun t =>add (prefixCore S T t) (late t) := by
    funext t x; by_cases lt : t<T <;> simp [prefixCore,late,add,lt,show (T≤t) ↔ ¬t<T by omega]
  have a := Region.linear (prefixCore S T) late (2^k) S 0
  rw [←split,shared_suffix late k l S T 0 (le_trans (Nat.le_add_right _ _) room) finish
    (fun t h x=>by simp [late,show ¬T≤t by omega])] at a
  have full : response late (2^l) T 0=response Q (2^l) T 0 := by
    apply Interior.causal
    intro s y h₁ h₂
    have inside : |y|≤((T+s:Nat):Int)-S := by rw [abs_le]; omega
    simp only [late,Nat.le_add_right,ite_true,Interior.core,ite_eq_left inside]
  have exact_split : Q=fun t=>add (Interior.core T t) (outside T t) := by
    funext t x; by_cases p : |x|≤(t:Int)-T <;> simp [Interior.core,outside,add,p]
  have b:=Region.linear (Interior.core T) (outside T) (2^l) T 0
  rw [←exact_split] at b
  rw [a,full,b,exterior]
  exact (by decide : ∀ a b c : Bool, xor (xor a (xor b c)) b=xor a c) _ _ _


/-- For every prescribed divisibility step there are arbitrarily long sets of
    qualifying widths with one *physical* terminal age. With r and j fixed,
    the i-th active cone starts at 18+d+2*2^k and ends at the displayed age,
    independently of i. -/
theorem common_epochs (K : Nat) (pos : 0<K) :
    ∃ v L : Nat, 0<L ∧ ∀ r i j : Nat, i<j →
      let k := v+r+i*L
      let m := 2^((j-i)*L)-1
      let d := 2^k*(3*m)
      2^r≤d ∧ K∣d ∧ m%2=1 ∧
      response (pulse 2 0) (3*m) 0 0=true ∧
      18+d+2*2^k+2^k=18+3*2^(v+r+j*L) := by
  obtain ⟨v,u,odd,fac⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : K≠0)
  let L:=u.totient
  have up : 0<u := by obtain ⟨a,h⟩:=odd; omega
  have lp : 0<L:=Nat.totient_pos.mpr up
  refine ⟨v,L,lp,?_⟩
  intro r i j hj
  dsimp only
  let n:=(j-i)*L
  have np : 0<n:=Nat.mul_pos (by omega) lp
  have powpos := Nat.two_pow_pos n
  have eu : 2^L ≡ 1 [MOD u] := Nat.ModEq.pow_totient odd.coprime_two_left
  have modone : 2^n ≡ 1 [MOD u] := by
    have h:=eu.pow (j-i)
    rw [show n=L*(j-i) by dsimp [n]; ring,pow_mul]; simpa only [one_pow] using h
  have div : u∣2^n-1 := (Nat.modEq_iff_dvd' (by omega : 1≤2^n)).mp modone.symm
  have parity : (2^n-1)%2=1 := by
    obtain ⟨a,eq⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [eq,Nat.pow_succ]; have := Nat.two_pow_pos a; omega
  have weight : 0<3*(2^n-1) := by omega
  have large : 2^r≤2^(v+r+i*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have grow := large.trans (Nat.le_mul_of_pos_right (2^(v+r+i*L)) weight)
  have kval : 2^v∣2^(v+r+i*L) := pow_dvd_pow _ (by omega)
  have step := Nat.mul_dvd_mul kval (dvd_trans div (dvd_mul_left _ 3))
  rw [←fac] at step
  refine ⟨grow,step,parity,Translated.third_block _ parity,?_⟩
  have expand : 2^(v+r+j*L)=2^(v+r+i*L)*2^n := by
    rw [←pow_add]; congr 1
    dsimp [n]
    have hh : i*L+(j-i)*L=j*L := by rw [←Nat.add_mul,show i+(j-i)=j by omega]
    omega
  change 18+2^(v+r+i*L)*(3*(2^n-1))+2*2^(v+r+i*L)+2^(v+r+i*L)=_
  rw [expand]
  have sp : 2^n=(2^n-1)+1 := by omega
  nth_rw 2 [sp]
  ring

end Rule30Submission.Active
