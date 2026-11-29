import R017
import Ruliology.CellularAutomata.Rule30LeftUnbounded

namespace Rule30Submission.Blocks
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30Submission.SourceMemory

-- Births of a quadratic source, written as mutually exclusive cases.
def birth (a b c d : Bool) := if c then (!a && !b) else ((a == d) && (a ^^ b))

theorem source_step (t : Nat) (x : Int) :
    Q (t+1) x=birth (cell t (x-1)) (cell t x) (cell t (x+1)) (cell t (x+2)) := by
  simp only [Q,cell,show x+1-1=x by omega,show x+1+1=x+2 by omega]
  exact (by decide : ∀ a b c d : Bool, (rule a b c && rule b c d)=birth a b c d) _ _ _ _

theorem source_exclusion (t : Nat) (x : Int) (h : Q (t+1) x=true) :
    Q t (x-1)=false ∧ Q t x=false := by
  rw [source_step] at h
  simp only [Q,show x-1+1=x by omega]
  exact (by decide : ∀ a b c d : Bool, birth a b c d=true →
    (a && b)=false ∧ (b && c)=false) _ _ _ _ h

private theorem join (z : Field) (n t : Nat) : run z (n+t)=run (run z n) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg L ih

def skip (q : Nat) (z : Field) : Field := fun x => three (z (x-q)) (z x) (z (x+q))

private theorem double_skip (q : Nat) (z : Field) : skip q (skip q z)=skip (q+q) z := by
  funext x
  simp only [skip,three,show x-(q:Int)-q=x-((q+q:Nat):Int) by omega,
    show x+(q:Int)+q=x+((q+q:Nat):Int) by omega,sub_add_cancel,add_sub_cancel_right]
  simp [Bool.xor_left_comm,Bool.xor_comm]

private theorem dyadic (k : Nat) (z : Field) : run z (2^k)=skip (2^k) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_two,join,ih,ih,double_skip]

def Bounded (z : Field) (A : Nat) := ∀ x : Int, x < -(A:Int) ∨ (A:Int)<x → z x=false

private theorem row_bound (A : Nat) : Bounded (cell A) A := by
  intro x h; rcases h with h|h
  · exact cell_eq_false_of_lt _ _ h
  · exact cell_eq_false_of_gt _ _ h

private theorem run_bound (z : Field) (A : Nat) (h : Bounded z A) (t : Nat) :
    Bounded (run z t) (A+t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro x hx
    have quiet (y : Int) (hy : x-1≤y ∧ y≤x+1) := ih y (by rcases hx with hx|hx <;> omega)
    rw [run,L,quiet _ (by omega),quiet _ (by omega),quiet _ (by omega)]; rfl

private theorem net_bound (A n : Nat) : Bounded (net A n) (A+n) := by
  intro x hx
  have e := congrFun (duhamel A n) x
  rw [add,row_bound _ x hx,run_bound _ A (row_bound A) n x hx,Bool.false_xor] at e
  exact e.symm

def edges (z : Field) (A h : Nat) := (z ((h:Int)-A),z ((A:Int)-h))

-- Each stride copies both edge strips through depth q-1 exactly.
theorem stride (A h k m : Nat) (small : h<2^k) (z : Field) (hb : Bounded z A) :
    edges (run z (m*2^k)) (A+m*2^k) h=edges z A h := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    let q := 2^k
    let H := A+m*q
    have bound : Bounded (run z (m*q)) H := run_bound z A hb (m*q)
    have hq : h<q := small
    rw [Nat.succ_mul,join,dyadic,← ih]
    change edges (skip q (run z (m*q))) (A+(m*q+q)) h=edges (run z (m*q)) H h
    rw [show A+(m*q+q)=H+q by dsimp [H]; omega]
    simp only [edges,skip,three]
    rw [bound _ (Or.inl (by omega : (h:Int)-((H+q:Nat):Int)-q < -(H:Int))),
      bound _ (Or.inl (by omega : (h:Int)-((H+q:Nat):Int) < -(H:Int))),
      bound _ (Or.inr (by omega : (H:Int)<((H+q:Nat):Int)-h)),
      bound _ (Or.inr (by omega : (H:Int)<((H+q:Nat):Int)-h+q)),
      show (h:Int)-((H+q:Nat):Int)+q=h-H by omega,
      show ((H+q:Nat):Int)-h-q=(H:Int)-h by omega]
    simp

private theorem extract_net (A n h : Nat) :
    edges (net A n) (A+n) h =
    ((edges (cell (A+n)) (A+n) h).1 ^^ (edges (run (cell A) n) (A+n) h).1,
     (edges (cell (A+n)) (A+n) h).2 ^^ (edges (run (cell A) n) (A+n) h).2) := by
  simp only [duhamel A n,edges,add]
  simp [Bool.xor_left_comm,Bool.xor_comm]

-- At all positive multiples of the chosen stride, the true row and the net
-- source block both read 1,0. This also specifies what future full blocks add.
theorem protected_blocks (A lower : Nat) :
    ∃ h k : Nat, 2*A+lower<h ∧ h<2^k ∧ ∀ m : Nat, 0<m →
      edges (cell (A+m*2^k)) (A+m*2^k) h=(true,false) ∧
      edges (net A (m*2^k)) (A+m*2^k) h=(true,false) := by
  obtain ⟨h,deep,T,black⟩ := Rule30LeftUnbounded.D_infinitely_many_black (2*A+lower)
  let k := h+T+1
  have grow (n : Nat) : n<2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have big := grow k
  have hk : h≤k := by dsimp [k]; omega
  have small : h<2^k := by omega
  refine ⟨h,k,deep,small,?_⟩
  intro m hm
  have long : 2^k≤m*2^k := by simpa using Nat.mul_le_mul_right (2^k) (show 1≤m by omega)
  have tk : T≤k := by dsimp [k]; omega
  have west := black (A+m*2^k) (by omega)
  have east := ((per_R_periodic h).pow_mono hk).mul m A
  rw [R_lt (show 2*A<h by omega)] at east
  have colors : edges (cell (A+m*2^k)) (A+m*2^k) h=(true,false) :=
    Prod.ext west east
  refine ⟨colors,?_⟩
  rw [extract_net,colors,stride A h k m small _ (row_bound A)]
  simp only [edges,row_bound A _ (Or.inr (by omega : (A:Int)<(h:Int)-A)),
    row_bound A _ (Or.inl (by omega : (A:Int)-h < -(A:Int)))]
  rfl

theorem later_blocks (A h k m b : Nat) (small : h<2^k)
    (start : edges (cell (A+m*2^k)) (A+m*2^k) h=(true,false))
    (finish : edges (cell (A+(m+b)*2^k)) (A+(m+b)*2^k) h=(true,false)) :
    edges (net (A+m*2^k) (b*2^k)) (A+(m+b)*2^k) h=(false,false) := by
  rw [Nat.add_mul,← Nat.add_assoc] at finish ⊢
  rw [extract_net,finish,stride _ h k b small _ (row_bound _),start]
  rfl

def lag (P : Nat) (f : Nat → Bool) (t : Nat) := xor (f (t+P)) (f t)

private theorem repeat_mul (f : Nat → Bool) (T p : Nat)
    (per : ∀ t≥T,f (t+p)=f t) (n : Nat) (t : Nat) (ht : T≤t) :
    f (t+n*p)=f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih]

theorem lag_nonperiodic (f : Nat → Bool) (P : Nat) (hp : 0<P)
    (nonper : ¬EventuallyPeriodic f) : ¬EventuallyPeriodic (lag P f) := by
  rintro ⟨T,q,hq,per⟩
  have wide (m : Nat) : ∀ t≥T,lag (m*P) f (t+q)=lag (m*P) f t := by
    induction m with
    | zero => simp [lag]
    | succ m ih =>
      intro t ht
      have a := ih t ht
      have b := per (t+m*P) (by omega)
      simp only [lag] at a b ⊢
      rw [Nat.succ_mul]
      rw [show t+q+(m*P+P)=(t+m*P+q)+P by omega,
          show t+(m*P+P)=(t+m*P)+P by omega,
          show t+q+m*P=t+m*P+q by omega] at *
      exact (by decide : ∀ a b c d e f : Bool,
        xor b c=xor e f → xor a b=xor d e → xor a c=xor d f) _ _ _ _ _ _ a b
  let n := q*P
  apply nonper
  refine ⟨T,n+n,by dsimp [n]; positivity,?_⟩
  intro t ht
  have h := repeat_mul (lag n f) T q (wide q) P t ht
  rw [Nat.mul_comm P q] at h
  change xor (f (t+n+n)) (f (t+n))=xor (f (t+n)) (f t) at h
  rw [← Nat.add_assoc]
  exact (by decide : ∀ a b c : Bool, xor a b=xor b c → a=c) _ _ _ h

theorem fixed_center (A lower : Nat) : ∃ h k : Nat, 2*A+lower<h ∧ h<2^k ∧ ∀ m : Nat, 0<m →
    ∀ P : Nat, 0<P → ¬EventuallyPeriodic (lag P (fun t => run (net A (m*2^k)) t 0)) := by
  obtain ⟨h,k,deep,small,prop⟩ := protected_blocks A lower
  refine ⟨h,k,deep,small,?_⟩
  intro m hm P hp
  apply lag_nonperiodic _ P hp
  have long : 2^k≤m*2^k := by simpa using Nat.mul_le_mul_right (2^k) (show 1≤m by omega)
  have e := (prop m hm).2
  have rad : (((A+m*2^k-h:Nat):Int))=((A+m*2^k:Nat):Int)-h := by omega
  apply bounded_asymmetry _ (A+m*2^k) (A+m*2^k-h)
  · have w := congrArg Prod.fst e
    have v := congrArg Prod.snd e
    simp only [edges] at w v
    rw [shell,rad,show -(((A+m*2^k:Nat):Int)-h)=(h:Int)-(A+m*2^k:Nat) by omega,w,v]; rfl
  · intro j hj
    rw [shell,net_bound A _ _ (Or.inl (by omega)),net_bound A _ _ (Or.inr (by omega))]; rfl

-- Consecutive genuine emissions cannot erase a finite source row with a last one.
theorem last_source_survives (t : Nat) (r : Int) (hit : Q t r=true)
    (last : ∀ x>r,Q t x=false) :
    add (L (Q t)) (Q (t+1)) (r+1)=true := by
  have no : Q (t+1) (r+1)=false := by
    cases e : Q (t+1) (r+1) with
    | false => rfl
    | true =>
      have h := (source_exclusion t (r+1) e).1
      rw [show r+1-1=r by omega,hit] at h; contradiction
  rw [add,L,show r+1-1=r by omega,hit,last _ (by omega),last _ (by omega),no]
  rfl

def mirror (z : Field) := ∀ x : Int,z (-x)=z x

private theorem mirror_step (z : Field) (h : mirror z) : mirror (L z) := by
  intro x
  simp only [L,show -x-1= -(x+1) by omega,show -x+1= -(x-1) by omega]
  rw [h (x+1),h x,h (x-1)]
  simp [three,Bool.xor_left_comm,Bool.xor_comm]

theorem mirror_center (z : Field) (h : mirror z) (t : Nat) : run z t 0=z 0 := by
  have keep (n : Nat) : mirror (run z n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact mirror_step _ ih
  induction t with
  | zero => rfl
  | succ t ih =>
    change three (run z t (-1)) (run z t 0) (run z t 1)=_
    rw [keep t 1,ih]
    simp [three,Bool.xor_left_comm,Bool.xor_comm]

-- The packet immediately following the genuine emissions at ages 6 and 7.
theorem actual_silent_packet (x : Int) : net 6 2 x=decide
    ((-6≤x ∧ x≤ -2) ∨ (2≤x ∧ x≤6)) := by
  by_cases h : -8≤x ∧ x≤8
  · obtain ⟨lo,hi⟩ := h
    interval_cases x <;> decide +kernel
  · rw [net_bound 6 2 x (by omega),decide_eq_false (by omega)]

theorem actual_pair_center (t : Nat) : run (net 6 2) t 0=false := by
  have h : mirror (net 6 2) := by
    intro x
    rw [actual_silent_packet,actual_silent_packet]
    congr 1
    apply propext; omega
  rw [mirror_center _ h,actual_silent_packet]; rfl

theorem determined_source (t : Nat) : Q t (-1)=(cell t 0 && !(cell (t+1) 0)) := by
  exact (by decide : ∀ a b c : Bool, (a && b)=(b && !(rule a b c))) _ _ _

-- The period-difference of the bond immediately to the west can be eliminated.
theorem west_source_difference (P t : Nat)
    (now : cell (t+P) 0=cell t 0) (next : cell (t+1+P) 0=cell (t+1) 0) :
    lag P (fun a => Q a (-1)) t=false := by
  simp only [lag,determined_source,now,show t+P+1=t+1+P by omega,next,Bool.xor_self]

private theorem seed_read (n : Nat) : run (cell 0) n 0=true := by
  have h : mirror (cell 0) := by intro x; simp [cell]
  rw [mirror_center _ h]; rfl

private theorem total (B t : Nat) : cell (B+t) 0 =
    xor true (xor (run (net 0 B) t 0) (net B t 0)) := by
  have e := congrFun (duhamel 0 (B+t)) 0
  simpa only [Nat.zero_add,add,seed_read,aligned_split 0 B t] using e

theorem live_obligation (B P t : Nat) (agree : cell (B+t+P) 0=cell (B+t) 0) :
    lag P (fun s => net B s 0) t=lag P (fun s => run (net 0 B) s 0) t := by
  rw [Nat.add_assoc,total,total] at agree
  exact (by decide : ∀ a b c d : Bool,
    xor true (xor a b)=xor true (xor c d) → xor b d=xor a c) _ _ _ _ agree

-- Exactly the same difference with the genuine emissions left running forever.
theorem continuing_sums (A : Nat) : ∃ k : Nat, ∀ m : Nat, 0<m → ∀ P : Nat, 0<P →
    ¬EventuallyPeriodic (lag P (fun t =>
      xor (net A (m*2^k+t) 0) (net (A+m*2^k) t 0))) := by
  obtain ⟨_,k,_,_,fixed⟩ := fixed_center A 0
  refine ⟨k,?_⟩
  intro m hm P hp
  simpa only [aligned_split A (m*2^k),add,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    using fixed m hm P hp

end Rule30Submission.Blocks
