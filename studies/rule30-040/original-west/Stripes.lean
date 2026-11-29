import Origin
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

namespace Rule30Submission.RootStripes
open Ruliology.CellularAutomata Rule30Realization Rule30Jen Rule30FiniteConfigs
open Rule30Submission.Origin

private def color (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => !(color b n)

private theorem local_inverse : ∀ a b c d e f v : Bool,
    rule a b c=(!v) → rule b c d=v → rule c d e=(!v) → rule d e f=v → a=v := by decide

/-- Rule 150 control for the irreversible Rule 30 predecessor test. -/
theorem linear_control : let r (a b c : Bool) := xor (xor a b) c
    r false false false=false ∧ r false false true=true ∧ r false true true=false ∧ r true true true=true := by decide

theorem linear_inverse_fails : let r (a b c : Bool) := xor (xor a b) c
    ¬ ∀ a b c d e f v : Bool, r a b c=(!v) → r b c d=v → r c d e=(!v) → r d e f=v → a=v := by
  dsimp only
  intro h
  exact Bool.false_ne_true (h false false false true true true true rfl rfl rfl rfl)

private theorem invert_cell (x : Int → Bool) (t : Nat) (p : Int) (v : Bool)
    (a : evol x (t+1) (p+1)=(!v)) (b : evol x (t+1) (p+2)=v)
    (c : evol x (t+1) (p+3)=(!v)) (d : evol x (t+1) (p+4)=v) : evol x t p=v := by
  have out (i : Int) : evol x (t+1) (p+i)=rule (evol x t (p+(i-1))) (evol x t (p+i))
      (evol x t (p+(i+1))) := by simp only [evol,show p+i-1=p+(i-1) by omega,Int.add_assoc]
  rw [out] at a b c d
  exact local_inverse _ _ _ _ _ _ _ (by simpa using a) (by simpa using b) (by simpa using c) (by simpa using d)

private def Stripe (x : Int → Bool) (b : Bool) (t h : Nat) :=
  ∀ d : Nat, h≤d → evol x t (-(d:Int))=color b d

private theorem prev (x : Int → Bool) (b : Bool) (t h : Nat) (out : Stripe x b (t+1) h) :
    Stripe x b t (h+4) := by
  intro d hd
  obtain ⟨n,rfl⟩ : ∃ n,d=n+4 := ⟨d-4,by omega⟩
  rw [show color b (n+4)=color b n by simp [color]]
  apply invert_cell
  · rw [show -((n+4:Nat):Int)+1= -((n+3:Nat):Int) by omega,out _ (by omega)]; simp [color]
  · rw [show -((n+4:Nat):Int)+2= -((n+2:Nat):Int) by omega,out _ (by omega)]; simp [color]
  · rw [show -((n+4:Nat):Int)+3= -((n+1:Nat):Int) by omega,out _ (by omega)]; rfl
  · rw [show -((n+4:Nat):Int)+4= -(n:Int) by omega,out _ (by omega)]

private theorem rewind (x : Int → Bool) (b : Bool) (t h : Nat) (out : Stripe x b t h) :
    Stripe x b 0 (h+4*t) := by
  induction t generalizing h with
  | zero => simpa using out
  | succ n ih =>
    have v := ih (h+4) (prev x b n h out)
    exact (show h+4+4*n=h+4*(n+1) by omega) ▸ v

private theorem stationary (x : Int → Bool) (S : Nat) (b : Bool)
    (c : ∀ n, S≤n → evol x n 0=b)
    (mask : ∀ n, S≤n → (evol x n 0 || evol x n 1)=true) : Stripe x b S 0 := by
  have cols (d : Nat) : ∀ n, S≤n → evol x n (-(d:Int))=color b d ∧
      (evol x n (-(d:Int)) || evol x n (-(d:Int)+1))=true := by
    induction d with
    | zero => intro n hn; simpa [color] using And.intro (c n hn) (mask n hn)
    | succ d ih =>
      intro n hn
      have left := evol_left x n (-(d:Int))
      rw [(ih (n+1) (by omega)).1,(ih n hn).2] at left
      have pos : -((d+1:Nat):Int)= -(d:Int)-1 := by omega
      rw [pos,show -(d:Int)-1+1= -(d:Int) by omega,left,(ih n hn).1]
      cases e : color b d <;> simp [color,e]
  exact fun d _ => (cols d S (by omega)).1

private theorem even_color (b : Bool) (k : Nat) : color b (2*k)=b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2*(k+1)=2*k+1+1 by omega]; simp [color,ih]

/-- A permanent black center fixes the original west to an exact checkerboard
at every depth from 4T on, irrespective of the eastern starting row. -/
theorem black_tail (x : Int → Bool) (T k : Nat) (bound : 4*T≤2*k)
    (c : ∀ n, T≤n → evol x n 0=true) :
    x (-((2*k:Nat):Int))=true ∧ x (-((2*k+1:Nat):Int))=false := by
  have h := rewind x true T 0 (stationary x T true c (fun n hn => by rw [c n hn];rfl))
  exact ⟨(h _ (by omega)).trans (even_color true k),
    (h _ (by omega)).trans (by simp [color,even_color])⟩

private def ZeroPrefix (x : Int → Bool) (t w : Nat) :=
  ∀ j : Nat, 1≤j → j≤w → evol x t (j:Int)=false

private theorem zero_step (x : Int → Bool) (t w : Nat) (hw : 0<w) (c : evol x t 0=false) :
    ZeroPrefix x (t+1) w ↔ ZeroPrefix x t (w+1) := by
  constructor
  · intro y
    have localPair (k : Nat) (hk : k<w) (off : evol x t (k:Int)=false) :
        evol x t ((k:Int)+1)=false ∧ evol x t ((k:Int)+2)=false := by
      have v := y (k+1) (by omega) (by omega)
      change rule (evol x t (((k+1:Nat):Int)-1)) (evol x t ((k+1:Nat):Int))
          (evol x t (((k+1:Nat):Int)+1))=false at v
      rw [show ((k+1:Nat):Int)-1=(k:Int) by omega,off,
        show ((k+1:Nat):Int)+1=(k:Int)+2 by omega] at v
      simpa [rule] using v
    have known (k : Nat) (hk : k≤w) : evol x t (k:Int)=false ∧ evol x t ((k:Int)+1)=false := by
      induction k with
      | zero => exact ⟨c,(localPair 0 hw c).1⟩
      | succ k ih =>
        have v := localPair k (by omega) (ih (by omega)).1
        simpa only [Nat.cast_succ,show (k:Int)+1+1=(k:Int)+2 by omega] using v
    intro j hj last
    have h := (known (j-1) (by omega)).2
    rwa [show ((j-1:Nat):Int)+1=(j:Int) by omega] at h
  · intro old j lo hi
    change rule (evol x t ((j:Int)-1)) (evol x t (j:Int)) (evol x t ((j:Int)+1))=false
    have l : evol x t ((j:Int)-1)=false := by
      by_cases h : j=1
      · subst j; exact c
      · rw [←show ((j-1:Nat):Int)=(j:Int)-1 by omega];exact old _ (by omega) (by omega)
    rw [l,old _ lo (by omega),← show ((j+1:Nat):Int)=(j:Int)+1 by omega,old _ (by omega) (by omega)];rfl

/-- During n white driver ticks the first eastern cell is white exactly when
all n+1 eastern cells were white at launch. -/
theorem white_cone (x : Int → Bool) (S n : Nat) (c : ∀ j<n, evol x (S+j) 0=false) :
    evol x (S+n) 1=false ↔ ∀ j : Nat, 1≤j → j≤n+1 → evol x S (j:Int)=false := by
  have run (m w : Nat) (hm : m≤n) (hw : 0<w) : ZeroPrefix x (S+m) w ↔ ZeroPrefix x S (w+m) := by
    induction m generalizing w with
    | zero => simp
    | succ m ih =>
      have v := (zero_step x (S+m) w hw (c m (by omega))).trans (ih (w+1) (by omega) (by omega))
      simpa only [Nat.add_assoc S m 1,show w+1+m=w+(m+1) by omega] using v
  have unit : evol x (S+n) 1=false ↔ ZeroPrefix x (S+n) 1 := by
    constructor
    · intro h j lo hi;rw [show j=1 by omega];exact h
    · intro h;exact h 1 (by decide) (by decide)
  simpa only [ZeroPrefix,show 1+n=n+1 by omega] using unit.trans (run n 1 (by omega) (by decide))

private theorem east_edge (x : Int → Bool) (seed : x 0=true) (east : ∀ j : Int, 0<j → x j=false) :
    ∀ n : Nat, evol x n (n:Int)=true ∧ ∀ p : Int, (n:Int)<p → evol x n p=false := by
  intro n
  induction n with
  | zero => exact ⟨seed,east⟩
  | succ n ih =>
    constructor
    · change rule (evol x n (((n+1:Nat):Int)-1)) (evol x n ((n+1:Nat):Int)) (evol x n (((n+1:Nat):Int)+1))=true
      rw [show ((n+1:Nat):Int)-1=(n:Int) by omega,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)];rfl
    · intro p hp
      change rule (evol x n (p-1)) (evol x n p) (evol x n (p+1))=false
      rw [ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

/-- For a white tail the genuine initial east supplies a black at +T. It
activates site +1 by 2T-1, giving the opposite original checkerboard. -/
theorem white_tail (x : Int → Bool) (T k : Nat) (hT : 0<T) (bound : 4*(2*T-1)≤2*k)
    (seed : x 0=true) (east : ∀ j : Int, 0<j → x j=false) (c : ∀ n, T≤n → evol x n 0=false) :
    x (-((2*k:Nat):Int))=false ∧ x (-((2*k+1:Nat):Int))=true := by
  let S := T+(T-1)
  have gate : evol x S 1=true := by
    apply Bool.eq_true_of_not_eq_false
    intro off
    have z := (white_cone x T (T-1) (fun j _ => c _ (by omega))).mp off T (by omega) (by omega)
    rw [(east_edge x seed east T).1] at z
    contradiction
  have mask (n : Nat) (hn : S≤n) : (evol x n 0 || evol x n 1)=true := by
    have g := Rule30FiniteBlackRuns.black_stays x 0 S (n-S) (fun j _ => c _ (by dsimp [S];omega)) gate (n-S) (by omega)
    rw [show S+(n-S)=n by omega,Int.zero_add] at g
    rw [g]; simp
  have h := rewind x false S 0 (stationary x S false (fun n hn => c _ (by dsimp [S] at hn;omega)) mask)
  have age : S=2*T-1 := by dsimp [S];omega
  rw [age] at h
  exact ⟨(h _ (by omega)).trans (even_color false k),
    (h _ (by omega)).trans (by simp [color,even_color])⟩

/-- Any measured constant word, including period one at every onset. -/
theorem constant_root (T P k : Nat) (hp : 0<P) (bound : 8*T≤2*k)
    (b : Bool) (measured : ∀ j<P, Rule30Prize.center (T+j)=b) :
    root T P (-((2*k:Nat):Int))=b ∧ root T P (-((2*k+1:Nat):Int))=(!b) := by
  have c (n : Nat) (hn : T≤n) : evol (root T P) n 0=b := by
    rw [exact_trace,word,ite_eq_right (Nat.not_lt.mpr hn),measured _ (Nat.mod_lt _ hp)]
  cases b with
  | true => exact black_tail (root T P) T k (by omega) c
  | false =>
    have hT : 0<T := by
      by_contra h
      have zero : T=0 := by omega
      have h0 := measured 0 hp
      rw [zero] at h0; exact Bool.false_ne_true h0.symm
    exact white_tail (root T P) T k hT (by omega) (anchor T P hp) (east T P) c

theorem period_one (T k : Nat) (large : 8*T≤2*k) :
    root T 1 (-((2*k:Nat):Int))=Rule30Prize.center T ∧
    root T 1 (-((2*k+1:Nat):Int))=(!(Rule30Prize.center T)) := by
  apply constant_root T 1 k (by decide) large
  intro j hj; rw [show j=0 by omega,Nat.add_zero]

end Rule30Submission.RootStripes
