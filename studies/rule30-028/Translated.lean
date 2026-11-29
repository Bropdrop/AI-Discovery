import NestTransfer
import NestSlice
import Interior
import BondErase

namespace Rule30Submission.Translated
open Ruliology.CellularAutomata Rule30Jen
open Rule30Submission.SourceMemory Rule30Submission.Scale Rule30Submission.NestTransfer
open Rule30Submission.NestSlice

-- A forward-opening cone confined to one dyadic time block. b,c are on the coarse lattice.
def Cone (f : Nat → Field) (p b : Nat) (c : Int) : Prop :=
  ∀ t x, f t x=true → ∃ u<p, t=p*b+u ∧
    x-(p:Int)*c≤(u:Int) ∧ (p:Int)*c-x≤(u:Int)

private theorem zero_read (n t : Nat) (x : Int) :
    response (fun _ _ => false) n t x=false := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,jh,ih,Bool.xor_false]

theorem cell_read (r : Nat) (f : Nat→Field) (j : Nat) (y : Int) :
    compress r f j y=response f (2^r) (2^r*j) (((2^r:Nat):Int)*y) := by
  simpa only [Nat.mul_one,response] using (tower r f 1 j y).symm

private theorem separated (p b j : Nat) (c y : Int) (hp : 0<p) (off : j≠b ∨ y≠c)
    (s u : Nat) (z : Int) (hu : u<p) (time : p*j+s=p*b+u)
    (support₁ : z-(p:Int)*c≤u) (support₂ : (p:Int)*c-z≤u)
    (cone₁ : z-(p:Int)*y+s<p) (cone₂ : (p:Int)*y-z+s<p) : False := by
  have hs : s<p := by omega
  have same : j=b := by
    rcases lt_trichotomy j b with e|e|e
    · have v := Nat.mul_le_mul_left p (show j+1≤b by omega)
      rw [Nat.mul_succ] at v; omega
    · exact e
    · have v := Nat.mul_le_mul_left p (show b+1≤j by omega)
      rw [Nat.mul_succ] at v; omega
  subst j; have e : u=s := by omega
  have pn : (0:Int)≤p := by omega
  rcases lt_trichotomy y c with e'|e'|e'
  · have v := Int.mul_le_mul_of_nonneg_left (show y+1≤c by omega) pn
    rw [Int.mul_add,Int.mul_one] at v; omega
  · simp [e'] at off
  · have v := Int.mul_le_mul_of_nonneg_left (show c+1≤y by omega) pn
    rw [Int.mul_add,Int.mul_one] at v; omega

-- The complete translated cone, with arbitrary source values, compresses to exactly one cell.
theorem isolate (r b : Nat) (c : Int) (f : Nat→Field) (supp : Cone f (2^r) b c)
    (j : Nat) (y : Int) :
    compress r f j y = (pulse b c j y && compress r f b c) := by
  by_cases time : j=b
  · by_cases space : y=c
    · subst j; subst y; simp [pulse]
    · rw [show pulse b c j y=false by simp [pulse,space],Bool.false_and]
      rw [cell_read,←zero_read (2^r) (2^r*j) (((2^r:Nat):Int)*y)]
      apply Interior.causal
      intro s z cone₁ cone₂
      cases h : f (2^r*j+s) z with
      | false => rfl
      | true =>
        obtain ⟨u,hu,eqn,a,e⟩ := supp _ _ h
        exact False.elim (separated (2^r) b j c y (Nat.two_pow_pos _) (Or.inr space)
          s u z hu eqn a e cone₁ cone₂)
  · rw [show pulse b c j y=false by simp [pulse,time],Bool.false_and]
    rw [cell_read,←zero_read (2^r) (2^r*j) (((2^r:Nat):Int)*y)]
    apply Interior.causal
    intro s z cone₁ cone₂
    cases h : f (2^r*j+s) z with
    | false => rfl
    | true =>
      obtain ⟨u,hu,eqn,a,e⟩ := supp _ _ h
      exact False.elim (separated (2^r) b j c y (Nat.two_pow_pos _) (Or.inl time)
        s u z hu eqn a e cone₁ cone₂)

theorem factor (r N b : Nat) (c : Int) (f : Nat→Field) (supp : Cone f (2^r) b c) :
    response f (2^r*N) 0 0 =
      (response (pulse b c) N 0 0 && response f (2^r) (2^r*b) (((2^r:Nat):Int)*c)) := by
  have eqn : compress r f=fun j y => pulse b c j y && compress r f b c := by
    funext j y; exact isolate _ _ _ _ supp _ _
  have tower₀ := tower r f N 0 0
  simp only [Nat.mul_zero,Int.mul_zero] at tower₀
  rw [eqn] at tower₀
  rw [tower₀,←cell_read]
  cases e : compress r f b c with
  | false => simp [zero_read]
  | true => simp

-- At the last local tick the central impulse propagates with coefficient one.
private theorem witness (p b : Nat) (c : Int) (hp : 0<p) :
    Cone (pulse (p*b+(p-1)) ((p:Int)*c)) p b c := by
  intro t x v
  have v' := Bool.and_eq_true_iff.mp v
  obtain ⟨a,h⟩ := v'; simp only [decide_eq_true_eq] at a h
  subst t; subst x; exact ⟨p-1,by omega,rfl,by omega,by omega⟩

private theorem shift_atom (B t n : Nat) (c x : Int) :
    response (pulse B c) n t x=response (pulse B 0) n t (x-c) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one =>
    change pulse B c t x = pulse B 0 t (x-c)
    simp [pulse,sub_eq_zero]
  | more n ih jh =>
    simp only [response,jh,ih,pulse]
    simp only [show (x-(n+1:Nat)=c) ↔ (x-c-(n+1:Nat)=0) by omega,
      show (x+(n+1:Nat)=c) ↔ (x-c+(n+1:Nat)=0) by omega]

theorem universal_iff (r N b : Nat) (c : Int) :
    (∀ f, Cone f (2^r) b c → response f (2^r*N) 0 0=false) ↔ response (pulse b c) N 0 0=false := by
  constructor
  · intro all_zero
    let p := 2^r
    have hp : 0<p := Nat.two_pow_pos _
    let f := pulse (p*b+(p-1)) ((p:Int)*c)
    have supp : Cone f p b c := witness p b c hp
    have v := all_zero f supp
    rw [factor r N b c f supp] at v
    have local_ : response f p (p*b) ((p:Int)*c)=true := by
      dsimp [f]
      rw [shift_atom,sub_self]
      have h := young r p (p*b) 0 (by dsimp [p]; omega) (by dsimp [p]; omega)
      dsimp [p] at h ⊢
      simpa only [Nat.sub_self,Int.natAbs_zero,decide_true] using h
    change (response (pulse b c) N 0 0 && response f p (p*b) ((p:Int)*c))=false at v
    simpa only [local_,Bool.and_true] using v
  · intro h f hf; rw [factor r N b c f hf,h,Bool.false_and]

-- Split off a translated cone before erasing it. Previously removed regions may overlap.
def inside (r b : Nat) (c : Int) (t : Nat) (x : Int) : Prop :=
  2^r*b≤t ∧ t<2^r*(b+1) ∧ x-((2^r:Nat):Int)*c≤(t-2^r*b:Nat) ∧
    ((2^r:Nat):Int)*c-x≤(t-2^r*b:Nat)
instance (r b : Nat) (c : Int) (t : Nat) (x : Int) : Decidable (inside r b c t x) := by
  unfold inside; infer_instance

def trim (r b : Nat) (c : Int) (f : Nat → Field) (t : Nat) (x : Int) : Bool :=
  if inside r b c t x then false else f t x

theorem erase (r N b : Nat) (c : Int) (f : Nat→Field) (off : response (pulse b c) N 0 0=false) :
    response (trim r b c f) (2^r*N) 0 0=response f (2^r*N) 0 0 := by
  let part (t : Nat) (x : Int) := if inside r b c t x then f t x else false
  have supp : Cone part (2^r) b c := by
    intro t x h
    have a : inside r b c t x := by
      by_contra absent; simp [part,absent] at h
    obtain ⟨lo,hi,w,e⟩ := a
    rw [Nat.mul_succ] at hi
    exact ⟨t-2^r*b,by omega,by omega,w,e⟩
  have split : f = fun t => add (trim r b c f t) (part t) := by
    funext t x; by_cases i : inside r b c t x <;> simp [trim,part,i,add]
  have h := Region.linear (trim r b c f) part (2^r*N) 0 0
  rw [←split,factor r N b c part supp,off,Bool.false_and,Bool.xor_false] at h
  exact h.symm

structure Window where
  scale : Nat
  block : Nat
  site : Int

def window_off (w : Window) (d : Nat) : Prop :=
  ∃ N, d=2^w.scale*N ∧ response (pulse w.block w.site) N 0 0=false

def puncture : List Window → (Nat→Field) → Nat → Field
  | [], f => f
  | w::ws, f => puncture ws (trim w.scale w.block w.site f)

theorem erase_many (ws : List Window) (f : Nat→Field) (d : Nat)
    (valid : ∀ w∈ws, window_off w d) : response (puncture ws f) d 0 0=response f d 0 0 := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨N,e,quiet⟩ := valid w (by simp)
    rw [puncture,ih _ (fun v hv => valid v (by simp [hv])),e]
    exact erase w.scale N w.block w.site f quiet

-- The next central time block is inactive on every width 3*m, irrespective of m.
theorem second_block (m : Nat) : response (pulse 1 0) (3*m) 0 0=false := by
  have hbox : BondErase.Box (pulse 1 0) 2 := by
    intro t x bad
    by_cases t=1 <;> by_cases x=0 <;> simp_all [pulse]
  have again (n j : Nat) (hn : 2≤n) :
      response (pulse 1 0) (n+j*6) 0 0=response (pulse 1 0) n 0 0 :=
    BondErase.compact_tail_period (pulse 1 0) 2 1 n j 0 hbox hn (by decide)
  by_cases small : m<2
  · interval_cases m <;> decide +kernel
  · by_cases even : m%2=0
    · rw [show 3*m=6+((m-2)/2)*6 by omega,again _ _ (by decide)]
      decide +kernel
    · rw [show 3*m=3+((m-1)/2)*6 by omega,again _ _ (by decide)]
      decide +kernel

theorem third_block (m : Nat) (odd : m%2=1) :
    response (pulse 2 0) (3*m) 0 0=true := by
  have hbox : BondErase.Box (pulse 2 0) 3 := by
    intro t x bad
    by_cases t=2 <;> by_cases x=0 <;> simp_all [pulse]
  have again (n j : Nat) (hn : 3≤n) :
      response (pulse 2 0) (n+j*12) 0 0=response (pulse 2 0) n 0 0 :=
    BondErase.compact_tail_period (pulse 2 0) 3 2 n j 0 hbox hn (by decide)
  by_cases first : m%4=1
  · rw [show 3*m=3+((m-1)/4)*12 by omega,again _ _ (by decide)]
    decide +kernel
  · rw [show 3*m=9+((m-3)/4)*12 by omega,again _ _ (by decide)]
    decide +kernel

theorem translated_core (r m A : Nat) :
    response (trim r 1 0 (fun s => Interior.core A (A+s))) (2^r*(3*m)) 0 0 =
    response (Interior.core A) (2^r*(3*m)) A 0 := by
  rw [erase r (3*m) 1 0 _ (second_block m)]
  suffices h : ∀ (n t : Nat), response (Interior.core A) n (A+t) 0=
      response (fun s => Interior.core A (A+s)) n t 0 by
    exact (h _ 0).symm
  intro n t
  induction n using Nat.twoStepInduction generalizing t with
  | zero => rfl
  | one => rfl
  | more n ih jh => simp only [response,show A+t+1=A+(t+1) by omega,jh,ih]

end Rule30Submission.Translated
